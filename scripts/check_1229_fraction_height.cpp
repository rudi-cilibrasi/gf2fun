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
#include <string>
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

GF2X unpack(const Bits& aligned, int d) {
    GF2X x;
    GF2XFromBytes(x, reinterpret_cast<const unsigned char*>(aligned.data()), 8*width);
    x >>= width*64-1-d;
    return x;
}

// An irreducible of degree m splits over F_(2^20) into factors
// of degree m/gcd(m,20). Test whether all such degrees are <=3.
bool smooth(const GF2X& a) {
    if (deg(a) < 0 || deg(a) > n/2) throw std::runtime_error("invalid numerator");
    if (deg(a) <= 1) return true;
    GF2XModulus field(a);
    GF2X x(INIT_MONO,1), y=x, t;
    for (int j = 1; j <= 60; ++j) {
        SqrMod(y,y,field);
        if (j == 40) t=y+x;
    }
    MulMod(t,t,y+x,field);
    for (int j = 0; j < 10; ++j) SqrMod(t,t,field);
    return IsZero(t);
}

int height(Bits f, Bits u, GF2X* numerator) {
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
        // For height only we may skip all words which cannot affect
        // subsequent decisions. For a numerator keep both complete rows.
        if (!numerator && left <= 63) break;
        int first = numerator ? 0 : width - (left+63)/64;
        __m128i carry = _mm_setzero_si128();
        for (int i = first; i < width; ++i) {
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
    int h = (n-std::abs(delta))/2;
    if (numerator) *numerator = unpack(delta < 0 ? f : u,h);
    return h;
}

int reference(GF2X f, GF2X u, const GF2X* a) {
    while (deg(u) > n/2) {
        f %= u;
        swap(f,u);
    }
    if (a && u != *a) throw std::runtime_error("numerator mismatch");
    return std::max(deg(u), n-deg(f));
}
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--test-factors") {
        ZZ mask;
        while (std::cin >> mask) std::cout << smooth(polynomial(mask)) << '\n';
        return 0;
    }
    bool screen = argc == 5 && std::string(argv[4]) == "--smooth";
    if (!screen && argc != 4) return 2;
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
    unsigned long tested = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+:tested)
    for (long i = 0; i < limit; ++i) {
        GF2X start;
        for (int j = 0; j < n; ++j)
            if ((data[i][j/8] >> (j%8)) & 1) start += basis[j];
        if (IsZero(start)) throw std::runtime_error("zero input");
        GF2X x = start;
        for (int j = 0; j < n; ++j) {
            GF2X a;
            GF2X* num = screen ? &a : nullptr;
            int h = height(f, top(x,n-1),num);
            bool hit = screen && smooth(a);
            if ((i < 8 || j == 0 || h <= 605 || hit) && h != reference(modulus,x,num))
                throw std::runtime_error("Euclidean mismatch");
            tested += screen;
            if (hit) {
                #pragma omp critical
                std::cout << i << " " << j << " " << h << std::endl;
            }
            results[i][j] = h;
            SqrMod(x,x,field);
        }
        if (x != start) throw std::runtime_error("orbit did not close");
    }
    if (screen) std::cout << "tested " << tested << std::endl;
    std::ofstream out(argv[3],std::ios::binary);
    for (const auto& row : results)
        out.write(reinterpret_cast<const char*>(row.data()), 2*n);
    return out ? 0 : 1;
}
