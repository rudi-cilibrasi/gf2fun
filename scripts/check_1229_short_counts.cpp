// Binary irreducible counts by degree for sparse primitive-value bounds.
// g++ -O3 -march=native -fopenmp -std=c++17 check_1229_short_counts.cpp
#include <cstdint>
#include <iostream>
#include <utility>

using Word = std::uint64_t;
using Wide = __uint128_t;

static int degree(Word a) { return 63 - __builtin_clzll(a); }

static bool coprime(Word a, Word b) {
    while (b) {
        if (degree(a) < degree(b)) std::swap(a, b);
        a ^= b << (degree(a) - degree(b));
        if (!a) return b == 1;
    }
    return a == 1;
}

static Word spread(Word a) {
    a = (a | (a << 16)) & 0x0000ffff0000ffffULL;
    a = (a | (a << 8)) & 0x00ff00ff00ff00ffULL;
    a = (a | (a << 4)) & 0x0f0f0f0f0f0f0f0fULL;
    a = (a | (a << 2)) & 0x3333333333333333ULL;
    return (a | (a << 1)) & 0x5555555555555555ULL;
}

static bool irreducible(Word f, int d) {
    Word x = 2;
    for (int i = 1; i <= d; ++i) {
        Wide a = spread(x & 0xffffffffULL) | (Wide(spread(x >> 32)) << 64);
        while (a >> d) {
            int k = a >> 64 ? 64 + degree(a >> 64) : degree(Word(a));
            a ^= Wide(f) << (k-d);
        }
        x = Word(a);
        if (i < d && (i == 6 || d % i == 0) && !coprime(f, x ^ 2)) return false;
    }
    return x == 2;
}

int main() {
    for (int d = 2; d <= 30; ++d) {
        Word sparse = 0, medium = 0, total = 0;
        const int limit = d <= 24 ? d+1 : d <= 27 ? 13 : 11;
        for (int w = 3; w <= limit; w += 2) {
            Word count = 0;
            // Partition the interior bits by the position of their highest one.
            #pragma omp parallel for schedule(dynamic,1) reduction(+:count)
            for (int high = w-2; high < d; ++high) {
                Word bits = (Word(1) << (w-3))-1;
                while (bits < (Word(1) << (high-1))) {
                    Word f = 1 | (Word(1) << d) | (Word(1) << high) | (bits << 1);
                    if (irreducible(f, d)) ++count;
                    if (!bits) break;
                    Word low = bits & -bits, next = bits + low;
                    bits = next | (((next ^ bits) >> 2) / low);
                }
            }
            if (w <= 11) sparse += count;
            if (w <= 13) medium += count;
            total += count;
        }
        std::cout << d << ' ' << sparse << ' ' << (d <= 27 ? medium : 0)
                  << ' ' << (d <= 24 ? total : 0) << std::endl;
    }
}
