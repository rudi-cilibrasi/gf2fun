using Word = unsigned long long;
using Index = unsigned int;

struct Entry {
    Word low;
    Index high_and_residue, label;
};

__device__ Word reduced_low(Entry a, Entry b, Word modulus_low, Index modulus_high) {
    const Word low = a.low + b.low;
    const Index high = (a.high_and_residue & 65535) + (b.high_and_residue & 65535) + (low < a.low);
    return low - (high > modulus_high || (high == modulus_high && low >= modulus_low) ? modulus_low : 0);
}

extern "C" __global__ void index_queries(
    const Entry *values, const Entry *targets, const Index *offsets, Index size,
    Index partition, Index first_bucket, Index width, Index table_mask,
    Word modulus_low, Index modulus_high, Word *tables) {
    const Index i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= size)
        return;
    const Index bucket = first_bucket + blockIdx.y;
    const Entry t = targets[i];
    const Index needed = (bucket + partition - (t.high_and_residue >> 16)) % partition;
    Word *table = tables + Word(blockIdx.y) * (table_mask + 1);
    for (Index j = offsets[needed]; j < offsets[needed + 1]; ++j) {
        const Word low = reduced_low(t, values[j], modulus_low, modulus_high);
        const Index id = 1 + (i << width) + (j - offsets[needed]);
        const Word entry = (low & 0xffffffff00000000ULL) | id;
        Index slot = Index(low) & table_mask;
        while (atomicCAS(table + slot, 0ULL, entry))
            slot = (slot + 1) & table_mask;
    }
}

extern "C" __global__ void compare_pairs(
    const Entry *values, const Index *offsets, Index size, Index partition, Index first_bucket,
    Index table_mask, Word modulus_low, Index modulus_high,
    const Word *tables, Word *tested, Index *length, Index *output, Index capacity) {
    const Index i = blockIdx.x * blockDim.x + threadIdx.x;
    const Index bucket = first_bucket + blockIdx.y;
    Index count = 0;
    if (i < size) {
        const Entry a = values[i];
        const Index needed = (bucket + partition - (a.high_and_residue >> 16)) % partition;
        const Word *table = tables + Word(blockIdx.y) * (table_mask + 1);
        for (Index j = max(offsets[needed], i); j < offsets[needed + 1]; ++j) {
            const Entry b = values[j];
            if ((a.label ^ 1) == b.label)
                continue;
            ++count;
            const Word low = reduced_low(a, b, modulus_low, modulus_high);
            const Word prefix = low & 0xffffffff00000000ULL;
            Index slot = Index(low) & table_mask;
            while (const Word entry = table[slot]) {
                if ((entry & 0xffffffff00000000ULL) == prefix) {
                    const Index k = atomicAdd(length, 1U);
                    if (k < capacity) {
                        output[4*k] = bucket;
                        output[4*k + 1] = Index(entry) - 1;
                        output[4*k + 2] = a.label;
                        output[4*k + 3] = b.label;
                    }
                }
                slot = (slot + 1) & table_mask;
            }
        }
    }
    __shared__ Index subtotal[128];
    subtotal[threadIdx.x] = count;
    __syncthreads();
    for (Index step = 64; step; step >>= 1) {
        if (threadIdx.x < step)
            subtotal[threadIdx.x] += subtotal[threadIdx.x + step];
        __syncthreads();
    }
    if (threadIdx.x == 0)
        atomicAdd(tested + blockIdx.y, Word(subtotal[0]));
}
