// Recover minimal-polynomial weights from 1229 odd traces per exponent.
// Build on x86-64 with BMI, BMI2, PCLMULQDQ and POPCNT using
// g++ -O3 -march=native -std=c++17 -fopenmp FILE.cpp -lntl -lgmp
// Input: generator modulus as a decimal integer. Arguments: starting odd-index
// offset (first exponent = 2*offset+1), number of 65536-exponent blocks.
// Optional --through-519 appends every qualifying (weight, exponent)
// pair to its block's output line, in increasing exponent order.
// With --nonunits as the only argument, compute minima for odd
// multiples of each small prime below 2^30 directly with NTL.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <vector>
using namespace NTL;
using W = uint64_t;
constexpr int N = 1229, L = 20;
using Row = std::array<W, L>;
struct Mat {
    W a, b, c, d;
};
// The first residual is a unit. If both are units, pivot on the
// lower-degree row. Delta is the first degree budget minus the second.
// After cancellation skip a run of zero bits in the second residual.
static inline Mat jump(W f, W g, int &delta, int s) {
    W a = 1, b = 0, c = 0, d = 1;
    int done = 0;
    while (done < s) {
        bool odd = g & 1;
        W inv = -W(odd && delta > 0);
        W tf = f ^ g, ta = a ^ c, tb = b ^ d;
        f ^= tf & inv;
        a ^= ta & inv;
        b ^= tb & inv;
        delta = inv ? -delta : delta;
        if (odd) {
            g = tf;
            c = ta;
            d = tb;
        }
        int h = std::min<int>(_tzcnt_u64(g), s - done);
        g >>= h;
        a <<= h;
        b <<= h;
        delta += h;
        done += h;
    }
    return {a, b, c, d};
}
// Apply the two-by-two polynomial matrix to two packed polynomials.
// The residual pair is divided by x^s. Coefficient columns use s=0.
static inline void transform(W *a, W *b, Mat m, int len, int s) {
    __m128i t = _mm_set_epi64x(m.b, m.a), u = _mm_set_epi64x(m.d, m.c);
    __m128i q = _mm_setzero_si128(), r = q;
    for (int i = 0; i < len; i++) {
        __m128i v = _mm_set_epi64x(b[i], a[i]);
        __m128i x = _mm_xor_si128(_mm_clmulepi64_si128(t, v, 0), _mm_clmulepi64_si128(t, v, 17));
        __m128i y = _mm_xor_si128(_mm_clmulepi64_si128(u, v, 0), _mm_clmulepi64_si128(u, v, 17));
        a[i] = _mm_cvtsi128_si64(_mm_xor_si128(q, x));
        b[i] = _mm_cvtsi128_si64(_mm_xor_si128(r, y));
        q = _mm_srli_si128(x, 8);
        r = _mm_srli_si128(y, 8);
    }
    a[len] = _mm_cvtsi128_si64(q);
    b[len] = _mm_cvtsi128_si64(r);
    if (s)
        for (int i = 0; i < len; i++) {
            a[i] = (a[i] >> s) | (a[i + 1] << (64 - s));
            b[i] = (b[i] >> s) | (b[i + 1] << (64 - s));
        }
}
// g[j] is Tr(z^(2j+1)); f[j] is Tr(z^j). The rows of the accumulated
// matrix multiply (f,g), in that order, before dividing out the zero prefix.
// The lower-degree final row holds the odd and even parts of the reciprocal.
static int recover(const Row &input, W *out) {
    W f[24] = {1}, g[24] = {}, a[24] = {1}, b[24] = {}, c[24] = {}, d[24] = {1};
    memcpy(g, input.data(), L * 8);
    // f[0] uses its own even bits. Construct the first word by fixed-point iteration.
    for (int t = 0; t < 6; t++)
        f[0] = _pdep_u64(g[0], 0xaaaaaaaaaaaaaaaaULL) | _pdep_u64(f[0], 0x5555555555555555ULL);
    f[1] =
        _pdep_u64(g[0] >> 32, 0xaaaaaaaaaaaaaaaaULL) | _pdep_u64(f[0] >> 32, 0x5555555555555555ULL);
    for (int i = 2; i < L; i++)
        f[i] = _pdep_u64(g[i / 2] >> ((i % 2) * 32), 0xaaaaaaaaaaaaaaaaULL) |
               _pdep_u64(f[i / 2] >> ((i % 2) * 32), 0x5555555555555555ULL);
    // Each of 20 jumps uses at most 63 steps, so the matrix entries
    // fit a word. Arrays have room for the carry in transform.
    int delta = 0;
    for (int j = 0; j < N; j += 63) {
        int s = std::min(63, N - j);
        Mat M = jump(f[0], g[0], delta, s);
        if (j + s < N)
            transform(f, g, M, (N - j + 63) / 64, s);
        int len = (j + std::abs(delta) + 127) / 128 + 1;
        transform(a, c, M, len, 0);
        transform(b, d, M, len, 0);
    }
    W *odd = delta > 0 ? c : a, *even = delta > 0 ? d : b;
    int score = 0;
    for (int j = 0; j < 10; j++) {
        score += __builtin_popcountll(odd[j]) + __builtin_popcountll(even[j]);
    }
    if (out)
        for (int j = 0; j < L; j++)
            out[j] = _pdep_u64(odd[j / 2] >> ((j % 2) * 32), 0xaaaaaaaaaaaaaaaaULL) |
                     _pdep_u64(even[j / 2] >> ((j % 2) * 32), 0x5555555555555555ULL);
    return score;
}
W transpose(W x) {
    W t = (x ^ (x >> 7)) & 0x00aa00aa00aa00aaULL;
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & 0x0000cccc0000ccccULL;
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & 0x00000000f0f0f0f0ULL;
    return x ^ t ^ (t << 28);
}
constexpr int B = 65536;
// The rational series E*O/z holds the odd power sums. Only its
// numerator changes from one block to the next, by a modular shift.
struct Plane {
    GF2XModulus mod;
    GF2X num, inv, step;
    void init(const GF2X &a, const GF2XModulus &field, long base) {
        GF2X z = reverse(IrredPolyMod(a, field), N);
        if (deg(z) != N)
            abort();
        GF2X e, o;
        for (int i = 0; i <= N; i++)
            if (IsOne(coeff(z, i)))
                SetCoeff(i & 1 ? o : e, i / 2);
        build(mod, z);
        inv = InvTrunc(z, B);
        step = InvMod(PowerXMod(B, mod), z);
        num = MulMod(e * o, InvMod(PowerXMod(base, mod), z), mod);
    }
    void get(unsigned char *dest) {
        GF2X bits = MulTrunc(num, inv, B);
        BytesFromGF2X(dest, bits, B / 8);
        MulMod(num, num, step, mod);
    }
};
int main(int argc, char **argv) {
    ZZ mask;
    bool list = argc == 4 && !std::strcmp(argv[3], "--through-519");
    bool nonunits = argc == 2 && !std::strcmp(argv[1], "--nonunits");
    if ((argc != 3 && !list && !nonunits) || !(std::cin >> mask) || NumBits(mask) != N + 1)
        return 2;
    GF2X mod;
    for (int i = 0; i <= N; i++)
        if (bit(mask, i))
            SetCoeff(mod, i);
    if (!IterIrredTest(mod))
        return 2;
    GF2XModulus field(mod);
    if (nonunits) {
        for (long p : {36871L, 46703L}) {
            long least = N + 1, best = 0;
            for (long m = p; m < (1L << 30); m += 2 * p) {
                GF2X f = IrredPolyMod(PowerXMod(m, field), field);
                if (deg(f) != N)
                    return 2;
                if (weight(f) < least)
                    least = weight(f), best = m;
            }
            std::cout << p << " " << least << " " << best << std::endl;
        }
        return 0;
    }
    long base = std::stol(argv[1]), count = std::stol(argv[2]);
    if (base < 0 || count < 1 || count > 20000 || base > 2000000000L ||
        2 * (base + count * B) > 36871L * 46703)
        return 2;

    std::vector<Plane> planes(N);
#pragma omp parallel for
    for (int i = 0; i < N; i++)
        planes[i].init(PowerXMod(2 * i + 1, field), field, base);
    std::vector<unsigned char> raw(8 * ((N + 7) / 8) * (B / 8));
    std::vector<Row> rows(B);
    std::vector<int> weights(list ? B : 0);

    for (long j = 0; j < count; j++) {
#pragma omp parallel for
        for (int i = 0; i < N; i++)
            planes[i].get(&raw[i * (B / 8)]);
// Transpose the trace planes in 8-by-8 tiles.
#pragma omp parallel for
        for (int p = 0; p < B / 8; p++) {
            for (int i = 0; i < N; i += 8) {
                W x = 0;
                for (int l = 0; l < 8; l++)
                    x |= W(raw[(i + l) * (B / 8) + p]) << (8 * l);
                x = transpose(x);
                for (int l = 0; l < 8; l++)
                    reinterpret_cast<unsigned char *>(rows[8 * p + l].data())[i / 8] = x >> (8 * l);
            }
        }
        int least = 2000;
        long best = 0;
#pragma omp parallel
        {
            int low = 2000;
            long cand = 0;
#pragma omp for
            for (long p = 0; p < B; p++) {
                W out[L];
                long m = 2 * (base + j * B + p) + 1;
                bool control = p == 0 || p == B - 1 || p == (j * 1949 + 647) % B;
                int w = recover(rows[p], control ? out : nullptr);
                if (!(w & 1) || w > N)
                    abort();
                if (control) {
                    GF2X test = reverse(IrredPolyMod(PowerXMod(m, field), field), N);
                    if (GF2XFromBytes((unsigned char *)out, 160) != test) {
                        std::cerr << "failure " << m << " " << w << " vs " << weight(test)
                                  << std::endl;
                        abort();
                    }
                }
                bool unit = m % 36871 && m % 46703;
                if (list)
                    weights[p] = unit ? w : 2000;
                if ((w < low || (w == low && m < cand)) && unit)
                    low = w, cand = m;
            }
#pragma omp critical
            if (low < least || (low == least && cand < best))
                least = low, best = cand;
        }
        std::cout << j << " " << least << " " << best;
        if (list && least <= 519)
            for (long p = 0; p < B; p++)
                if (weights[p] <= 519)
                    std::cout << " " << weights[p] << " " << 2 * (base + j * B + p) + 1;
        std::cout << std::endl;
    }
}
