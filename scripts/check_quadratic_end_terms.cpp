// Read (order, degree) pairs from check_quadratic_trace_sieve --list.
// Requires NTL, PCLMULQDQ and BMI2. Compile with assertions enabled.
#include <NTL/GF2XFactoring.h>
#include <immintrin.h>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Checks require assertions"
#endif

using namespace NTL;
using Word = unsigned long;
static_assert(sizeof(Word) == 8);

Word product(Word x, Word y) {
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(
        _mm_set_epi64x(0,x), _mm_set_epi64x(0,y), 0));
}

// Search E with constant coefficient 1. v is the current T*E minus
// its constant. Pay one per new term of E and for all remaining bits of v.
bool possible(Word t, Word v, Word mask, int first, int budget) {
    if (__builtin_popcountl(v) <= budget) return true;
    if (!budget) return false;
    for (int i = first; i < 64; ++i) {
        // A new term at i or later leaves the low i bits unchanged.
        if (__builtin_popcountl(v & ((1UL << i)-1)) >= budget) break;
        if (possible(t, v ^ ((t << i) & mask), mask, i+1, budget-1)) return true;
    }
    return false;
}

// Odd trace bits 1,3,...,127. Can the prefix have fewer than ten taps?
bool sparse(Word odd) {
    if (!odd) return true;
    // Reconstruct W(Y) from W_odd(Y), since w_(2j) = w_j.
    Word even = _pdep_u64(odd, 0xaaaaaaaaaaaaaaaaUL);
    for (int i = 1; i <= 32; i *= 2)
        even |= _pdep_u64(even, 0x5555555555555555UL);
    // Divide by 1+W(Y) modulo Y^64 using successive Frobenius squares.
    Word t = odd;
    for (int i = 1; i < 64; i *= 2) {
        t ^= product(t, even);
        even = product(even, even);
    }
    int shift = __builtin_ctzl(t);
    t >>= shift;
    return possible(t, t^1, ~0UL >> shift, 1, 8);
}

// Divide X*f' by f modulo X^r, eliminating 64 low coefficients per step.
// The quotient gives the inverse-root traces at indices 1,...,r-1.
std::vector<Word> traces(const GF2X& f, int r) {
    int length = deg(f)/64+1, blocks = (r+63)/64;
    std::vector<Word> w(blocks+length);
    for (int i = 0; i < length; ++i)
        w[i] = f.xrep[i] & 0xaaaaaaaaaaaaaaaaUL;
    Word inv = InvTrunc(f,64).xrep[0];
    for (int i = 0; i < blocks; ++i) {
        Word a = product(w[i],inv);
        __m128i b = _mm_set_epi64x(0,a);
        Word hi = 0;
        for (int j = 0; j < length; ++j) {
            auto p = _mm_clmulepi64_si128(_mm_set_epi64x(0,f.xrep[j]), b, 0);
            w[i+j] ^= hi ^ _mm_cvtsi128_si64(p);
            hi = _mm_extract_epi64(p,1);
        }
        w[i+length] ^= hi;
        assert(!w[i]);
        w[i] = a;
    }
    return w;
}

void verify(int n, int r, const GF2XModulus& field, bool audit) {
    std::vector<int> primes;
    int q = r, phi = r;
    for (int p = 3; q > 1; p += 2) {
        if (p*p > q) p = q;
        if (q%p) continue;
        phi -= phi/p;
        primes.push_back(p);
        while (q%p == 0) q /= p;
    }
    GF2X z;
    ZZ e = ((ZZ(1)<<n)-1)/r;
    for (int b = 2; ; ++b) {
        GF2X x;
        for (int a = b, i = 0; a; a >>= 1, ++i)
            if (a&1) SetCoeff(x,i);
        PowerMod(z,x,e,field);
        bool ok = IsOne(PowerMod(z,r,field));
        for (int p : primes)
            if (IsOne(PowerMod(z,r/p,field))) ok = false;
        if (ok) break;
    }
    GF2X f = IrredPolyMod(z,field);
    assert(deg(f) == n);
    auto w = traces(f,r);
    int num = 0, direct = 0;
    // A minimum unit in a doubling orbit is odd and at most r/2.
    for (int u = 1; u <= r/2 && num < phi/n; u += 2) {
        int x = 2*u;
        while (x > u) {
            x *= 2;
            if (x >= r) x -= r;
        }
        if (x < u || std::gcd(u,r) > 1) continue;
        ++num;
        // The constant of X*f'/f is zero. The trace of z^0 is n mod 2.
        Word odd = 0;
        for (int j = 1, y = u; j <= 127; j += 2) {
            Word bit = y ? (w[y/64] >> (y%64)) & 1 : n%2;
            odd |= bit << (j/2);
            y += 2*u;
            if (y >= r) y -= r;
        }
        bool inspect = n < 255 || sparse(odd);
        direct += inspect;
        if (!inspect && !audit) continue;
        GF2X g = IrredPolyMod(PowerMod(z,u,field),field);
        assert(deg(g) == n);
        int taps = 0;
        for (int j = 1; j <= std::min(127,(n-1)/2); ++j)
            taps += IsOne(coeff(g,j));
        if (taps < 10 || weight(g) < 23) {
            int tenth = 0, count = 0;
            for (int j = 1; j < n; ++j)
                if (IsOne(coeff(g,j)) && ++count == 10) tenth = j;
            std::printf("W %d %d %ld %d %d\n",r,n,weight(g),taps,tenth);
        }
        if (audit) {
            GF2X series = MulTrunc(diff(g)<<1,InvTrunc(g,128),128);
            for (int j = 1; j <= 127; j += 2)
                assert(IsOne(coeff(series,j)) == ((odd >> (j/2)) & 1));
        }
    }
    assert(num*n == phi);
    std::printf("%d %d %d %d\n",r,n,num,direct);
}

// Independently generate prefixes with at most nine interior terms.
// Vary the first odd tap across the whole word, including degree 127.
void test_sparse() {
    std::mt19937 gen(127);
    for (int a = 1; a <= 129; a += 2) {
        for (int trial = 0; trial < 100; ++trial) {
            GF2X g(1);
            if (a <= 127) SetCoeff(g,a);
            for (int i = 0; i < trial%9; ++i) {
                int j = 1 + gen()%127;
                if (j >= a || !(j&1)) SetCoeff(g,j);
            }
            GF2X series = MulTrunc(diff(g)<<1,InvTrunc(g,128),128);
            Word odd = 0;
            for (int j = 1; j <= 127; j += 2)
                if (IsOne(coeff(series,j))) odd |= 1UL << (j/2);
            assert(sparse(odd));
        }
    }
}

int main(int argc, char** argv) {
    bool audit = argc == 2 && std::string(argv[1]) == "--audit";
    if (argc != 1 && !audit) return 2;
    test_sparse();
    std::vector<std::vector<int>> rows(3001);
    int n, r;
    while (std::cin >> r >> n) {
        assert(2 <= n && n <= 3000 && n < r && r <= n*n && r%2);
        rows[n].push_back(r);
    }
#pragma omp parallel for schedule(dynamic)
    for (int k = 2; k <= 3000; ++k) {
        if (rows[k].empty()) continue;
        GF2X f = BuildSparseIrred_GF2X(k);
        GF2XModulus field(f);
        for (int a : rows[k]) verify(k,a,field,audit);
    }
}
