using U=unsigned;
using L=long long;
using UL=unsigned long long;
constexpr int N=262144,D=32;
__constant__ U modulus[D]={MODULUS_WORDS};
__device__ int carry(L& a,int lane){
 int top=0;
 while(true){
   L high=a>>30;
   if(!__ballot_sync(~0u,high!=0))break;
   top+=__shfl_sync(~0u,(int)high,31);
   L c=__shfl_up_sync(~0u,high,1);
   a=(a&1073741823)+(lane?c:0);
 }
 return top;
}
// Each warp holds one base-2^30 residue (least significant digit in lane 0).
// With at most 1025 terms and a diagonal below 36871, all signed limb
// accumulators fit in 64 bits. Use the top three digits for a quotient
// estimate, then use a warp-wide integer comparison for the final correction.
__device__ U reduce_limb(L a,int lane){
 double t=double(__shfl_sync(~0u,a,31))+double(__shfl_sync(~0u,a,30))*0x1p-30+double(__shfl_sync(~0u,a,29))*0x1p-60;
 L estimate=__double2ll_rd(t/DIVISOR);
 a-=estimate*modulus[lane];
 int high=carry(a,lane);
 auto gt=__ballot_sync(~0u,a>modulus[lane]),lt=__ballot_sync(~0u,a<modulus[lane]);
 int correction=high<0?1:(high>0||gt>=lt?-1:0);
 if(correction){a+=correction*L(modulus[lane]);carry(a,lane);}
 return U(a);
}
extern "C" __global__ void multiply(const U* row,const U* col,const U* diag,const U* old,U* next){
 int i=blockIdx.x*(blockDim.x/32)+threadIdx.x/32,lane=threadIdx.x%32;
 L a=0;const U first=row[i], end=row[i+1];
 for(U j=first;j<end;j++)a+=__ldg(old+D*col[j]+lane);
 a*=diag[i];
 next[i*D+lane]=reduce_limb(a,lane);
}
extern "C" __global__ void project(const U* vec,const U* weights,UL* pieces){
 int limb=threadIdx.x%32,j=blockIdx.x*8+threadIdx.x/32;
 UL sum=0;
 for(int i=j;i<N;i+=gridDim.x*8)sum+=(UL)vec[i*D+limb]*weights[i];
 pieces[j*D+limb]=sum;
}
extern "C" __global__ void finish(const U* v,const U* target,const UL* pieces,UL* dst,int at){
 int k=threadIdx.x%32,g=threadIdx.x/32;UL a=0,b=0;
 for(int j=g;j<2048;j+=8)a+=pieces[j*D+k];
 for(int j=g;j<241;j+=8)b+=v[target[j]*D+k];
 __shared__ UL x[256],y[256]; x[threadIdx.x]=a;y[threadIdx.x]=b;__syncthreads();
 if(!g){a=0;b=0;for(int i=0;i<8;i++){a+=x[i*32+k];b+=y[i*32+k];}dst[at*64+k]=a;dst[at*64+32+k]=b;}
}
__device__ U idxstream(const U* p){U x;asm("ld.global.cs.u32 %0,[%1];":"=r"(x):"l"(p));return x;}
__device__ void wrstream(U* p,U x){asm("st.global.cs.u32 [%0],%1;"::"l"(p),"r"(x));}
extern "C" __global__ void sumblock(const U* row,const U* col,const U* old,U* partial) {
 int lane=threadIdx.x%32;
 int i=blockIdx.y*N+blockIdx.x*(blockDim.x/32)+threadIdx.x/32;
 U lo=row[i],hi=row[i+1];L v=0;
 for(U k=lo;k<hi;k++)v+=__ldg(old+D*idxstream(col+k)+lane);
 carry(v,lane);
 wrstream(partial+D*i+lane,(U)v);
}
extern "C" __global__ void combine(const U* partial,const U* diag,U* next,int blocks){
 int i=blockIdx.x*(blockDim.x/32)+threadIdx.x/32,lane=threadIdx.x%32;
 L a=0;for(int j=0;j<blocks;j++)a+=idxstream(partial+(j*N+i)*D+lane);
 a*=diag[i];
 next[i*D+lane]=reduce_limb(a,lane);
}
extern "C" __global__ void targets(const U* v,const U* ids,U* out,int j){
 int k=blockIdx.x*8+threadIdx.x/32,lane=threadIdx.x%32;
 if(k<241)out[(j*241+k)*D+lane]=v[ids[k]*D+lane];
}

// For fixed RHS v, table[j,i] is 2^(24j)*v[i] modulo C. A step adds
// a*v to a dense vector using the forty base-2^24 digits of a.
// The sum of the digit multipliers is below 40*2^24 < 2^30, so the
// limb accumulators and the signed carry in reduce_limb both fit.
extern "C" __global__ void shift24(const U* old, U* next) {
    int i = blockIdx.x*blockDim.x + threadIdx.x;
    next[i] = reduce_limb(L(old[i]) << 24, threadIdx.x%32);
}
extern "C" __global__ void add_scaled_rhs(U* value, const U* table,
                                          const U* coefficients, int at) {
    int i = blockIdx.x*blockDim.x + threadIdx.x;
    L total = value[i];
    for (int j=0; j<40; ++j) {
        total += L(table[j*N*D+i]) * coefficients[40*at+j];
    }
    value[i] = reduce_limb(total, threadIdx.x%32);
}
