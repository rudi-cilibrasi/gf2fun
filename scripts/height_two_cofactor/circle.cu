using U=unsigned;using L=long long;
constexpr int Q=1024, N=524800, DIG=43;
__device__ U endadd(U a,U b){U c=a+b;return c+(c<a);}
__device__ U fw(U v,U *buf){
 int t=threadIdx.x;
 #pragma unroll
 for(int k=1;k<32;k*=2){
  U z=__shfl_xor_sync(~0u,v,k);
  v=t&k?endadd(z,~v):endadd(z,v);
 }
 #pragma unroll
 for(int k=32;k<1024;k*=2){
  buf[t]=v;__syncthreads();U z=buf[t^k];__syncthreads();
  v=t&k?endadd(z,~v):endadd(z,v);
 }
 return v;
}
extern "C" __global__ void first(const int *map,const U* old,U* plane){
 __shared__ U temp[1024];int s=blockIdx.x,n=threadIdx.x,i=map[s*Q+n],limb=blockIdx.y;
 U z=i<0 || s==0?0:2*old[limb*(N+1)+i];
 plane[(limb*Q+s)*Q+n]=fw(z,temp);
}
extern "C" __global__ void transpose(const U* in,U* out){
 __shared__ U temp[32][33];int limb=blockIdx.z;
 int tx=threadIdx.x,ty=threadIdx.y;
 int x=blockIdx.x*32+tx,y=blockIdx.y*32+ty;
 #pragma unroll
 for(int j=0;j<32;j+=8)temp[ty+j][tx]=in[(limb*Q+y+j)*Q+x];
 __syncthreads(); x=blockIdx.y*32+tx;y=blockIdx.x*32+ty;
 #pragma unroll
 for(int j=0;j<32;j+=8)out[(limb*Q+y+j)*Q+x]=temp[tx][ty+j];
}
extern "C" __global__ void second(U* val){
 __shared__ U temp[1024];int i=(blockIdx.y*Q+blockIdx.x)*Q+threadIdx.x;
 val[i]=fw(val[i],temp);
}
extern "C" __global__ void lines(const U* rad,const int* dual,U* cross){
 __shared__ U temp[1024];int b=blockIdx.x,k=threadIdx.x,off=b*Q+k,limb=blockIdx.y;
 U t=fw(rad[(limb*Q+k)*Q+dual[off]],temp);
 U z=(t>>10)|(t<<22);
 cross[limb*Q*Q+off]=z==0xffffffffu?0:z;
}
