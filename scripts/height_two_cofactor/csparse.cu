__constant__ U modulus[DIG]={MOD_WORDS};
extern "C" __global__ void layout(const U* in,U* out,int nx,int ny){
 __shared__ U v[32][33];int tx=threadIdx.x,ty=threadIdx.y;
 int x=blockIdx.x*32+tx,y=blockIdx.y*32+ty;
 #pragma unroll
 for(int j=0;j<32;j+=8)if(x<nx&&y+j<ny)v[ty+j][tx]=in[(y+j)*nx+x];
 __syncthreads();x=blockIdx.y*32+tx;y=blockIdx.x*32+ty;
 #pragma unroll
 for(int j=0;j<32;j+=8)if(x<ny&&y+j<nx)out[(y+j)*ny+x]=v[tx][ty+j];
}
extern "C" __global__ void second_permute(U* val,const int* dual){
 __shared__ U temp[1024];int k=threadIdx.x,lambda=blockIdx.x,off=(blockIdx.y*Q+lambda)*Q;
 U z=fw(val[off+k],temp);
 temp[k]=z;__syncthreads();val[off+k]=temp[dual[lambda*Q+k]];
}
extern "C" __global__ void lines_flat(U*val){
 __shared__ U temp[1024];int off=(blockIdx.y*Q+blockIdx.x)*Q+threadIdx.x;
 U t=fw(val[off],temp);U z=(t>>10)|(t<<22);val[off]=z==0xffffffffu?0:z;
}
__device__ int normalize(L& a,L&b,int lane){
 int top=0;
 do{
  L ha=a>>22,hb=b>>22;unsigned mask=__ballot_sync(~0u,ha || ((lane<11)&&hb));
  if(!mask)break;
  top+=__shfl_sync(~0u,int(hb),10);
  L ca=__shfl_up_sync(~0u,ha,1),cb=__shfl_up_sync(~0u,hb,1),mid=__shfl_sync(~0u,ha,31);
  a=(a&4194303)+(lane?ca:0);b=lane<11?(b&4194303)+(lane?cb:mid):0;
 }while(true);
 return top;
}
extern "C" __global__ void sparsec(int nfirst,const U* old,U* now,const U* cross,const int* src,const int* child,const int* pull,const int* compact,const int* diag,int pole0,int pole1){
 int lane=threadIdx.x%32,j=blockIdx.x*4+threadIdx.x/32;if(j>=N)return;
 int i0,i1,i2=N,plus,sc=0;
 if(j<nfirst){plus=pull[j];i0=child[2*plus];i1=child[2*plus+1];}
 else if(j==N-1){plus=0;i0=N;i1=N;}
 else{int k=j-nfirst;sc=src[k];i0=compact[3*k];i1=compact[3*k+1];i2=compact[3*k+2];plus=sc%Q;}
 L a=0,b=0;
 #pragma unroll
 for(int k=0;k<2;++k){int bit=lane+32*k;L v=0;
  if(bit<DIG){v=old[plus*DIG+bit];if(j!=N-1){
   v+=Q*(L(old[pole0*DIG+bit])+old[pole1*DIG+bit]-old[i0*DIG+bit]-old[i1*DIG+bit]-old[i2*DIG+bit]);if(j>=nfirst)v+=cross[sc*DIG+bit];} v*=diag[j];}if(k)b=v;else a=v;
 }
 double top=double(__shfl_sync(~0u,b,10))+double(__shfl_sync(~0u,b,9))*0x1p-22+double(__shfl_sync(~0u,b,8))*0x1p-44;
 L quotient=__double2ll_rd(top / DIVISOR);L ca=modulus[lane],cb=lane<11?modulus[lane+32]:0;
 a-=quotient*ca;b-=quotient*cb;int high=normalize(a,b,lane);
 unsigned bg=__ballot_sync(~0u,b>cb),bl=__ballot_sync(~0u,b<cb),ag=__ballot_sync(~0u,a>ca),al=__ballot_sync(~0u,a<ca);
 int correction=high<0?1:(high>0||bg>bl||(bg==bl&&ag>=al)?-1:0);
 if(correction){a+=correction*ca;b+=correction*cb;normalize(a,b,lane);}
 now[j*DIG+lane]=U(a);if(lane<11)now[j*DIG+lane+32]=U(b);
}
