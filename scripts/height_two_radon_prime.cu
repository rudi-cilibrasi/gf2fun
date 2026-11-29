// Finite Radon transform and signed rows for q=1024 over F_36871.
constexpr int Q = 1024, P = 36871;
constexpr unsigned inverse_q = 21064;
static_assert((inverse_q*Q)%P == 1, "incorrect inverse Walsh normalization");

__device__ int residue(int x) {
    x %= P;
    return x < 0 ? x+P : x;
}

// The largest intermediate in any single transform is 2*Q*(P-1).
__device__ int walsh(int x, int* scratch) {
    int lane = threadIdx.x;
    #pragma unroll
    for (int stride = 1; stride < 32; stride *= 2) {
        int y = __shfl_xor_sync(0xffffffffu, x, stride);
        x = lane & stride ? y-x : x+y;
    }
    #pragma unroll
    for (int stride = 32; stride < Q; stride *= 2) {
        scratch[lane] = x;
        __syncthreads();
        int y = scratch[lane ^ stride];
        __syncthreads();
        x = lane & stride ? y-x : x+y;
    }
    return residue(x);
}

extern "C" __global__ void first(const int* orbit, const int* values, int* plane) {
    __shared__ int scratch[Q];
    int trace = blockIdx.x, at = trace*Q+threadIdx.x;
    int i = orbit[at];
    int x = i < 0 ? 0 : values[i]*(1+(trace != 0));
    plane[at] = walsh(x,scratch);
}

extern "C" __global__ void transpose(const int* input, int* output) {
    __shared__ int tile[32][33];
    int tx = threadIdx.x, ty = threadIdx.y;
    int x = blockIdx.x*32+tx, y = blockIdx.y*32+ty;
    #pragma unroll
    for (int j = 0; j < 32; j += 8) tile[ty+j][tx] = input[(y+j)*Q+x];
    __syncthreads();
    x = blockIdx.y*32+tx;
    y = blockIdx.x*32+ty;
    #pragma unroll
    for (int j = 0; j < 32; j += 8) output[(y+j)*Q+x] = tile[tx][ty+j];
}

extern "C" __global__ void second(int* plane) {
    __shared__ int scratch[Q];
    int i = blockIdx.x*Q+threadIdx.x;
    plane[i] = walsh(plane[i],scratch);
}

extern "C" __global__ void lines(const int* spectrum, const int* dual, int* sums) {
    __shared__ int scratch[Q];
    int lambda = threadIdx.x, i = blockIdx.x*Q+lambda;
    int x = walsh(spectrum[lambda*Q+dual[i]],scratch);
    sums[i] = x*inverse_q % P;
}

extern "C" __global__ void sparse(int size, int pull_count, const int* old, int* next,
                                  const int* sums, const int* source, const int* children,
                                  const int* pull, const int* compact, const int* diagonal,
                                  int pole0, int pole1) {
    int i = blockIdx.x*blockDim.x+threadIdx.x;
    if (i >= size) return;
    int poles = old[pole0]+old[pole1];
    int x;
    if (i < pull_count) {
        int p = pull[i];
        x = old[p]+Q*(poles-old[children[2*p]]-old[children[2*p+1]]);
    } else if (i == size-1) {
        x = old[0];
    } else {
        int j = i-pull_count;
        x = sums[source[j]]+Q*(poles-old[compact[3*j]]-old[compact[3*j+1]]-old[compact[3*j+2]]);
    }
    next[i] = unsigned(residue(x))*diagonal[i] % P;
}

__device__ unsigned long long block_sum(unsigned long long x, unsigned long long* scratch) {
    #pragma unroll
    for (int stride = 16; stride > 0; stride /= 2) x += __shfl_down_sync(0xffffffffu,x,stride);
    if ((threadIdx.x & 31) == 0) scratch[threadIdx.x >> 5] = x;
    __syncthreads();
    if (threadIdx.x < 32) {
        x = threadIdx.x < 8 ? scratch[threadIdx.x] : 0;
        #pragma unroll
        for (int stride = 16; stride > 0; stride /= 2) x += __shfl_down_sync(0xffffffffu,x,stride);
    }
    return x;
}

extern "C" __global__ void dotp(int size, const int* x, const int* u, int* partial) {
    __shared__ unsigned long long scratch[8];
    unsigned long long sum = 0;
    for (int j = blockIdx.x*blockDim.x+threadIdx.x; j < size; j += gridDim.x*blockDim.x) {
        sum += unsigned(x[j])*unsigned(u[j]);
    }
    sum = block_sum(sum,scratch);
    if (threadIdx.x == 0) partial[blockIdx.x] = sum % P;
}

extern "C" __global__ void finishdot(const int* partial, int* moments, int j) {
    __shared__ unsigned long long scratch[8];
    auto sum = block_sum(partial[threadIdx.x],scratch);
    if (threadIdx.x == 0) moments[j] = sum % P;
}
