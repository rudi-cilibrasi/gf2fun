// A warp computes one signed sparse row. Coefficients and diagonal bounds are
// checked by the host to keep every signed accumulator inside 64 bits.
using I64 = long long;
using U32 = unsigned;
constexpr I64 radix = 1LL << RADIX_BITS;
__constant__ I64 modulus[DIGITS] = { MODULUS_DIGITS };
struct alignas(16) Residue { U32 word[DIGITS]; };

__device__ I64 warp_sum(I64 value) {
    for (int shift = 16; shift; shift /= 2)
        value += __shfl_down_sync(0xffffffff, value, shift);
    return value;
}

__device__ Residue reduce(const I64 raw[DIGITS]) {
    // An approximate quotient avoids long division. The exact carry and
    // comparison below correct either rounding direction even at a multiple.
    double high = 0;
    #pragma unroll
    for (int i = 0; i < DIGITS; ++i)
        high = high * (1.0 / radix) + double(raw[i]);
    I64 quotient = __double2ll_rd(high * INVERSE_TOP);
    while (true) {
        Residue result;
        I64 carry = 0;
        #pragma unroll
        for (int i = 0; i < DIGITS; ++i) {
            I64 digit = raw[i] - quotient * modulus[i] + carry;
            result.word[i] = digit & (radix - 1);
            carry = digit >> RADIX_BITS;
        }
        if (carry < 0) { --quotient; continue; }
        if (carry > 0) { ++quotient; continue; }
        bool at_least_modulus = true;
        for (int i = DIGITS - 1; i >= 0; --i) {
            if (result.word[i] != modulus[i]) {
                at_least_modulus = result.word[i] > modulus[i];
                break;
            }
        }
        if (!at_least_modulus) return result;
        ++quotient;
    }
}

extern "C" __global__ void multiply(const U32* ptr, const unsigned short* col,
    const int* weight, const U32* diagonal, const Residue* old, Residue* next,
    int n, const Residue* additions, int index) {
    int lane = threadIdx.x & 31;
    int row = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (row >= n) return;
    I64 digits[DIGITS] = {};
    for (U32 j = ptr[row] + lane; j < ptr[row + 1]; j += 32) {
        Residue x = old[col[j]];
        int w = weight[j];
        #pragma unroll
        for (int i = 0; i < DIGITS; ++i) digits[i] += I64(x.word[i]) * w;
    }
    #pragma unroll
    for (int i = 0; i < DIGITS; ++i) digits[i] = warp_sum(digits[i]);
    if (!lane) {
        #pragma unroll
        for (int i = 0; i < DIGITS; ++i) {
            digits[i] *= diagonal[row];
            if (row == n - 1 && index >= 0) digits[i] += additions[index].word[i];
        }
        next[row] = reduce(digits);
    }
}

extern "C" __global__ void dot_warps(const Residue* x, const U32* u, I64* partial, int n) {
    int id = blockIdx.x * blockDim.x + threadIdx.x;
    Residue z = {};
    I64 w = 0;
    if (id < n) { z = x[id]; w = u[id]; }
    #pragma unroll
    for (int i = 0; i < DIGITS; ++i) {
        I64 sum = warp_sum(w * z.word[i]);
        if (!(threadIdx.x & 31)) partial[(id >> 5) * DIGITS + i] = sum;
    }
}

extern "C" __global__ void finish_dot(const I64* partial, Residue* out, int warps, int index) {
    I64 digits[DIGITS] = {};
    for (int j = threadIdx.x; j < warps; j += 32) {
        #pragma unroll
        for (int i = 0; i < DIGITS; ++i) digits[i] += partial[j * DIGITS + i];
    }
    #pragma unroll
    for (int i = 0; i < DIGITS; ++i) digits[i] = warp_sum(digits[i]);
    if (!threadIdx.x) out[index] = reduce(digits);
}
