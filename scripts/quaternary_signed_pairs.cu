// Detect every equal pair of modular sums in a block of residue classes.
using Word = unsigned long long;
using Index = unsigned int;

struct Entry {
    Word low, fraction;
    Index residue, label;
};

extern "C" __global__ void compare_sums(
    const Entry *values, const Index *offset, Index size, Index partition,
    Index width, Index table_mask, Word modulus_low, Index modulus_residue,
    const Index *buckets, Word *tables, Word *counts,
    Index *match_count, Index *matches, Index capacity) {
    const Index first = blockIdx.x * blockDim.x + threadIdx.x;
    const Index bucket = buckets[blockIdx.y];
    Word *table = tables + Word(blockIdx.y) * (table_mask + 1);
    Index count = 0;
    if (first < size) {
        const Entry a = values[first];
        for (Index wrap = 0; wrap < 2; ++wrap) {
            const Index needed = (bucket + wrap * modulus_residue + partition - a.residue) % partition;
            const Index start = offset[needed];
            for (Index second = max(start, first); second < offset[needed + 1]; ++second) {
                const Entry b = values[second];
                if ((a.label ^ 1) == b.label)
                    continue;
                // The host checks every ambiguous complementary pair of fractions.
                if ((a.fraction + b.fraction < a.fraction) != wrap)
                    continue;
                ++count;
                const Word low = a.low + b.low - wrap * modulus_low;
                const Word prefix = low & 0xffffffff00000000ULL;
                const Index record = (first << (width + 1)) | (wrap << width) | (second - start);
                const Word entry = prefix | (record + 1);
                Index slot = Index(low) & table_mask;
                for (;;) {
                    const Word old = atomicCAS(table + slot, 0ULL, entry);
                    if (old == 0)
                        break;
                    if ((old & 0xffffffff00000000ULL) == prefix) {
                        const Index k = atomicAdd(match_count, 1U);
                        if (k < capacity) {
                            matches[3*k] = bucket;
                            matches[3*k + 1] = Index(old) - 1;
                            matches[3*k + 2] = record;
                        }
                    }
                    slot = (slot + 1) & table_mask;
                }
            }
        }
    }
    __shared__ Index block_counts[128];
    block_counts[threadIdx.x] = count;
    __syncthreads();
    for (Index stride = 64; stride; stride >>= 1) {
        if (threadIdx.x < stride)
            block_counts[threadIdx.x] += block_counts[threadIdx.x + stride];
        __syncthreads();
    }
    if (threadIdx.x == 0)
        atomicAdd(counts + blockIdx.y, Word(block_counts[0]));
}
