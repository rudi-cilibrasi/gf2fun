#define P 36871u
#define N 262144u
typedef unsigned U;
typedef unsigned long long L;
extern "C" __global__ void mul(const U* ptr,const U* cols,const U* diag,const U* v,U* w) {
 int i=blockIdx.x*(blockDim.x/32)+threadIdx.x/32, lane=threadIdx.x%32;
 unsigned a=ptr[i],b=ptr[i+1],x=0;
 for(int j=a+lane;j<b;j+=32)x+=__ldg(v+cols[j]);
 for(int offset=16;offset;offset/=2)x+=__shfl_down_sync(0xffffffffu,x,offset);
 if(!lane)w[i]=(L)x*diag[i]%P;
}
extern "C" __global__ void dot(const U* u,const U* v,U* block){
 __shared__ L s[256];int lane=threadIdx.x;
 L r=0;for(int j=blockIdx.x*blockDim.x+lane;j<N;j+=gridDim.x*blockDim.x)r+=(L)u[j]*v[j];
 s[lane]=r;__syncthreads();for(int j=128;j;j/=2){if(lane<j)s[lane]+=s[lane+j];__syncthreads();}
 if(!lane)block[blockIdx.x]=s[0]%P;
}
extern "C" __global__ void finish(const U* block,const U* target,const U* v,U* stream,int k){
 __shared__ U a[256],b[256];int j=threadIdx.x;a[j]=block[j];b[j]=j<241?v[target[j]]:0;
 __syncthreads();for(int t=128;t;t/=2){if(j<t){a[j]+=a[j+t];b[j]+=b[j+t];}__syncthreads();}
 if(!j){stream[2*k]=a[0]%P;stream[2*k+1]=b[0]%P;}
}
