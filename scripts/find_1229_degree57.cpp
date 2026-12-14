// Search for a single unknown of relative degree 56 or 57.
// Build with -O3 -march=native -fopenmp -lntl on x86-64 with VPCLMULQDQ and BMI2.
// Input: hexadecimal field modulus and root. Output: index, binary degree,
// Frobenius index, generator shift, denominator, smooth numerator part, residual.
#include "known_offset_1229.hpp"
#include <cstdint>
#include <immintrin.h>
#include <limits>
#include <omp.h>
using namespace NTL;
using namespace offset1229;
static_assert(NTL_BITS_PER_LONG == 64);
using U = uint64_t;
using D = __uint128_t;
constexpr U mask = (1UL << 61) - 1, rhs = 1UL << 63;
U inverses[65536];
inline __m128i cl(U a, U b) {
    return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
}
inline U lo(__m128i p) { return _mm_cvtsi128_si64(p); }
using V256 = __m256i;
inline V256 product(V256 a, V256 b) { return _mm256_clmulepi64_epi128(a, b, 0); }
// Each 128-bit lane tests one denominator. The inverse doubles in precision
// twice from 16 bits. Starting at 1, take 19 Montgomery squares modulo v.
// The final comparison tests v | (X^(2^20)+X)^32 since v(0)=1.
inline int screen(U *v) {
    V256 m[4], b[4], a[4];
    for (int i = 0; i < 4; i++) {
        m[i] = _mm256_set_epi64x(0, v[2 * i + 1], 0, v[2 * i]);
        b[i] = _mm256_set_epi64x(0, inverses[v[2 * i + 1] & 65535], 0, inverses[v[2 * i] & 65535]);
        for (int j = 0; j < 2; j++)
            b[i] = product(product(b[i], b[i]), m[i]);
        a[i] = _mm256_set1_epi64x(1);
    }
    for (int j = 0; j < 19; j++) {
#pragma GCC unroll 4
        for (int i = 0; i < 4; i++) {
            V256 q = product(a[i], a[i]);
            a[i] = _mm256_srli_si256(q ^ product(product(q, b[i]), m[i]), 8);
        }
    }
    int bits = 0;
    for (int i = 0; i < 4; i++) {
        V256 cmp = _mm256_cmpeq_epi64(a[i], _mm256_set1_epi64x(1UL << 32));
        bits |= _mm256_movemask_pd(_mm256_castsi256_pd(cmp)) << (i * 4);
    }
    return _pext_u32(bits, 0x5555);
}
// Coefficients 1101 through 1228, omitting the modulus leading bit.
D top(const GF2X &p) {
    auto limb = [&](int i) -> D { return i < p.xrep.length() ? p.xrep[i] : 0; };
    return (limb(19) << 115) | (limb(18) << 51) | (limb(17) >> 13);
}
int solutions(const GF2X &w, D f, U *out) {
    // Bit i of t is [X^1228](w X^i mod F). Sliding windows give the
    // equations for the 48 leading zeroes followed by a one.
    D t = 0, a = top(w);
    for (int i = 0; i <= 108; i++) {
        D b = a >> 127;
        t |= b << i;
        a = (a << 1) ^ (f & -b);
    }
    U piv[61] = {}, free = mask;
    auto add = [&](U x) {
        while (x & mask) {
            int i = __builtin_ctzll(x);
            if (!piv[i]) {
                piv[i] = x;
                free ^= 1UL << i;
                return true;
            }
            x ^= piv[i];
        }
        return !x;
    };
    // Evaluation at zero and one after multiplication by X.
    U c = (U(t) << 1) & mask, p = c | (weight(w) & 1);
    for (int k = 1; k < 64; k *= 2)
        p ^= p << k;
    add(1 | rhs);
    add((1UL << 60) | rhs);
    add(mask | rhs);
    if (!add(c | IsOne(ConstTerm(w)) | rhs) || !add((p & mask) | rhs))
        return 0;
    for (int i = 0; i <= 48; ++i)
        if (!add((U(t >> i) & mask) | (i == 48 ? rhs : 0)))
            return 0;
    // Skip atypically large spaces. This search makes no exhaustion claim.
    if (__builtin_popcountll(free) > 12)
        return 0;
    auto solve = [&](U b) {
        for (int i = 60; i >= 0; i--)
            b |= U(__builtin_parityll(piv[i] & b)) << i;
        return b & mask;
    };
    out[0] = solve(rhs);
    int n = 1;
    while (free) {
        U ray = solve(free & -free);
        free &= free - 1;
        for (int i = 0; i < n; i++)
            out[i + n] = out[i] ^ ray;
        n *= 2;
    }
    return n;
}
int main(int argc, char **argv) {
    if ((argc != 3 && argc != 4) || (argc == 4 && std::string(argv[3]) != "--check"))
        throw std::invalid_argument("use START COUNT [--check]");
    long start = std::stol(argv[1]), count = std::stol(argv[2]);
    if (start < 0 || count < 1 || start > std::numeric_limits<long>::max() - count)
        throw std::invalid_argument("invalid interval");
    for (U v = 1; v < 65536; v += 2) {
        U b = 1;
        for (int i = 0; i < 4; i++)
            b = lo(cl(lo(cl(b, b)), v));
        inverses[v] = b & 65535;
    }
    GF2X F = read_mask(), r = read_mask();
    if (deg(F) != 1229 || !IterIrredTest(F) || IsZero(r) || deg(r) >= 1229)
        throw std::invalid_argument("invalid model");
    GF2XModulus m(F);
    auto orbit = conjugates(m, r, 1229);

    const long stride = 149;
    auto powers = shift_powers(m, PowerXMod(stride, m), start, count, 1229);
    long total = 0, goodcnt = 0, tests = 0;
    double begin = omp_get_wtime();
#pragma omp parallel for schedule(dynamic, 256) reduction(+ : total, goodcnt, tests)
    for (long i = start; i < start + count; i++) {
        GF2X w = MulMod(orbit[i % 1229], powers[i / 1229 - start / 1229], m);
        U out[4096];
        int n = solutions(w, top(F), out);
        total += n;
        for (int z = 0; z < n; z += 8) {
            unsigned bits = screen(out + z);
            unsigned todo = argc == 3 ? bits : 255;
            while (todo) {
                int k = __builtin_ctz(todo), j = z + k;
                bool hit = (bits >> k) & 1;
                todo &= todo - 1;
                GF2X v;
                GF2XFromBytes(v, (unsigned char *)&out[j], 8);
                GF2X a = MulMod(v, w, m);
                if (deg(a) != 1180 || !IsOne(ConstTerm(a)) || !(weight(a) & 1) || deg(v) != 60 ||
                    !(weight(v) & 1) || !IsOne(ConstTerm(v)) || hit != IsOne(remove_linear_base(v)))
                    throw std::logic_error("screen failed independent check");
                if (!hit)
                    continue;
                ++goodcnt;
                GF2X p = remove_linear_base(a);
                if (deg(p) != 1120 && deg(p) != 1140)
                    continue;
                ++tests;
                if (!IterIrredTest(p))
                    continue;
#pragma omp critical
                std::cout << i << " " << deg(p) << " " << i % 1229 << " " << stride * (i / 1229) << " "
                          << mask_hex(v) << " " << mask_hex(a / p) << " " << mask_hex(p) << std::endl;
            }
        }
    }
    std::cerr << total << " " << goodcnt << " " << tests << " " << omp_get_wtime() - begin << "s\n";
}
