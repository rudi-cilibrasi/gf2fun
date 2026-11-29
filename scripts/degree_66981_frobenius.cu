// The caller prepends the window and reduction routines in low_tap_frobenius.cu.
// Each block owns one modulus. Keep consecutive squares in shared memory.
extern "C" __global__ void run_powers(Word *values, const int *taps,
                                      const unsigned char *bits, int bit_width,
                                      int offset, int n, int words, int steps) {
    const int row = blockIdx.x;
    const int stride = words + 3;
    Word *global = values + (long long)row * stride;
    extern __shared__ Word local[];
    Word *source = local, *target = local + stride;
    for (int k = threadIdx.x; k < stride; k += blockDim.x) {
        source[k] = global[k];
        target[k] = 0;
    }
    const int a = taps[3*row], b = taps[3*row+1], c = taps[3*row+2];
    __syncthreads();
    for (int j = 0; j < steps; ++j) {
        for (int k = threadIdx.x; k < words; k += blockDim.x) {
            const int pos = 32*k;
            Word value = first_fold(source, n, pos, a, b, c);
            if (pos < 2*c) {
                value ^= surplus(source, n, pos, a, b, c) ^ surplus(source, n, pos-a, a, b, c)
                       ^ surplus(source, n, pos-b, a, b, c) ^ surplus(source, n, pos-c, a, b, c);
            }
            target[k] = value & low_mask(n-pos);
        }
        __syncthreads();
        if (bit_width && bits[(long long)row*bit_width + offset + j]) {
            const Word carry = (target[(n-1)/32] >> ((n-1)%32)) & 1;
            for (int k = threadIdx.x; k < words; k += blockDim.x) {
                const Word feedback = (k == 0) ^ (k == a/32 ? 1u << (a%32) : 0u)
                    ^ (k == b/32 ? 1u << (b%32) : 0u) ^ (k == c/32 ? 1u << (c%32) : 0u);
                const Word shifted = (target[k] << 1) ^ (k ? target[k-1] >> 31 : 0u);
                source[k] = (shifted ^ (carry ? feedback : 0u)) & low_mask(n-32*k);
            }
            __syncthreads();
        } else {
            Word *exchange = source;
            source = target;
            target = exchange;
        }
    }
    for (int k = threadIdx.x; k < words; k += blockDim.x) global[k] = source[k];
}
