extern "C" __global__ void project(const U* vec,const U* weights,unsigned long long* pieces){
 int limb=threadIdx.x%32+(blockIdx.y*32);
 if(limb>=DIG)return;
 unsigned long long sum=0;
 for(int i=blockIdx.x*8+threadIdx.x/32;i<N;i+=gridDim.x*8)sum+=(unsigned long long)vec[i*DIG+limb]*weights[i];
 pieces[(blockIdx.x*8+threadIdx.x/32)*DIG+limb]=sum;
}
extern "C" __global__ void finish(const unsigned long long* pieces,unsigned long long* records,int n,int j){
 int limb=threadIdx.x%32+blockIdx.y*32;
 int group=threadIdx.x/32;
 unsigned long long sum=0;if(limb<DIG)for(int i=group;i<n;i+=8)sum+=pieces[i*DIG+limb];
 __shared__ unsigned long long temp[256];temp[threadIdx.x]=sum;__syncthreads();
 if(!group && limb<DIG){sum=0;for(int i=0;i<8;i++)sum+=temp[i*32+threadIdx.x];records[j*DIG+limb]=sum;}
}
