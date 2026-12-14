// Exhaustive rational reconstruction in the certified generator coordinate.
// Build with C++17, NTL, -O3 -march=native -fopenmp (PCLMULQDQ required).
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace NTL;
using Word = std::uint64_t;
constexpr int n = 1229;
constexpr int width = 20;
using Bits = std::array<Word, width>;
using Record = std::array<unsigned char, 320>;

GF2X polynomial(const ZZ& mask) {
    GF2X f;
    for (int i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(f, i);
    return f;
}

// Place coefficient d at the high bit of the most significant word.
Bits top(const GF2X& f, int d) {
    Bits x{};
    const int shift = width*64-1-d;
    for (long i = 0; i < f.xrep.length(); ++i) {
        x[i] |= f.xrep[i] << shift;
        if (i+1 < width) x[i+1] = f.xrep[i] >> (64-shift);
    }
    return x;
}

int height(Bits f, Bits u) {
    // Both rows are aligned to their current degree bounds. Delta is
    // the first bound minus the second. The first row always leads in 1.
    int delta = 1;
    for (int left = n-1; left > 0; left -= 63) {
        Word a = f.back(), b = u.back();
        __m128i p = _mm_set_epi64x(0, 1), q = _mm_set_epi64x(1, 0);
        for (int k = 0; k < std::min(63, left); ++k) {
            Word lead = -(b >> 63);
            int swap = -int(delta > 0 && lead);
            Word next = (b ^ (a & lead)) << 1;
            a ^= (a ^ b) & Word(swap);
            b = next;
            __m128i row = _mm_slli_epi64(_mm_xor_si128(q,
                              _mm_and_si128(p, _mm_set1_epi64x(lead))), 1);
            p = _mm_xor_si128(p, _mm_and_si128(_mm_xor_si128(p, q),
                                               _mm_set1_epi32(swap)));
            q = row;
            delta = 1 + ((delta ^ swap) - swap);
        }
        if (left <= 63) break;
        // Apply the 2x2 polynomial matrix. Low words which cannot affect
        // any of the remaining leading bits can be discarded.
        __m128i carry = _mm_setzero_si128();
        for (int i = width - (left+63)/64; i < width; ++i) {
            auto x = _mm_set_epi64x(u[i], f[i]);
            auto y = _mm_xor_si128(_mm_clmulepi64_si128(x,p,0),
                                    _mm_clmulepi64_si128(x,p,17));
            auto z = _mm_xor_si128(_mm_clmulepi64_si128(x,q,0),
                                    _mm_clmulepi64_si128(x,q,17));
            auto out = _mm_xor_si128(carry, _mm_unpacklo_epi64(y,z));
            f[i] = _mm_cvtsi128_si64(out);
            u[i] = _mm_extract_epi64(out,1);
            carry = _mm_unpackhi_epi64(y,z);
        }
    }
    return (n-std::abs(delta))/2;
}

int reference(GF2X f, GF2X u) {
    while (deg(u) > n/2) {
        f %= u;
        swap(f,u);
    }
    return std::max(deg(u), n-deg(f));
}
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    ZZ m, a;
    if (!(std::cin >> m >> a)) return 2;
    auto modulus = polynomial(m);
    if (deg(modulus) != n || !IterIrredTest(modulus)) return 2;
    GF2XModulus field(modulus);
    auto f = top(modulus,n);
    std::vector<GF2X> basis{polynomial(a)};
    while (basis.size() < n) basis.push_back(SqrMod(basis.back(), field));
    long limit = std::stol(argv[2]);
    if (limit <= 0 || limit > 319583) return 2;
    std::vector<Record> data(limit);
    std::ifstream in(argv[1], std::ios::binary);
    if (!in.read(reinterpret_cast<char*>(data.data()), limit*sizeof(Record))) return 2;
    std::vector<std::array<unsigned short,n>> results(limit);
    #pragma omp parallel for schedule(dynamic, 16)
    for (long i = 0; i < limit; ++i) {
        GF2X start;
        for (int j = 0; j < n; ++j)
            if ((data[i][j/8] >> (j%8)) & 1) start += basis[j];
        if (IsZero(start)) throw std::runtime_error("zero input");
        GF2X x = start;
        for (int j = 0; j < n; ++j) {
            int h = height(f, top(x,n-1));
            if ((i < 8 || j == 0 || h <= 605) && h != reference(modulus,x))
                throw std::runtime_error("Euclidean mismatch");
            results[i][j] = h;
            SqrMod(x,x,field);
        }
        if (x != start) throw std::runtime_error("orbit did not close");
    }
    std::ofstream out(argv[3],std::ios::binary);
    for (const auto& row : results)
        out.write(reinterpret_cast<const char*>(row.data()), 2*n);
    return out ? 0 : 1;
}
