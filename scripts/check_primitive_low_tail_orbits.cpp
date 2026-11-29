// Build with c++ -O3 -std=c++17 SOURCE -lntl -lgmp -o check_orbits.
// Input: degree, three tap positions, number of index powers, then their prime divisors.
// Output records give the factor bit length and the Hamming weights of six field differences.
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <stdexcept>
using namespace NTL;

struct Powers {
    GF2X x, translate;
};

Powers power_pair(const ZZ& exponent, const GF2XModulus& modulus) {
    Powers v;
    set(v.x);
    set(v.translate);
    for (long i = NumBits(exponent) - 1; i >= 0; --i) {
        v.x = SqrMod(v.x, modulus);
        v.translate = SqrMod(v.translate, modulus);
        if (bit(exponent, i)) {
            v.x = MulByXMod(v.x, modulus);
            v.translate += MulByXMod(v.translate, modulus);
        }
    }
    return v;
}

// Power X^3+X^b+1 using three inexpensive one-place shifts.
GF2X cubic_power(const ZZ& exponent, long b, const GF2XModulus& modulus) {
    GF2X value(0, 1);
    for (long i = NumBits(exponent)-1; i >= 0; --i) {
        value = SqrMod(value, modulus);
        if (bit(exponent, i)) {
            const GF2X x1 = MulByXMod(value, modulus);
            const GF2X x2 = MulByXMod(x1, modulus);
            value += (b == 1 ? x1 : x2) + MulByXMod(x2, modulus);
        }
    }
    return value;
}

int main() {
    long n, a, b, c, count;
    while (std::cin >> n >> a >> b >> c >> count) {
        if (!(0 < a && a < b && b < c && c < n && count > 0))
            throw std::runtime_error("invalid input row");
        GF2X f;
        for (long i : {0L, a, b, c, n}) SetCoeff(f, i);
        const GF2XModulus modulus(f);
        const ZZ G = power2_ZZ(n) - 1;
        const Powers full = power_pair(G, modulus);
        if (!IsOne(full.x) || !IsOne(full.translate)) throw std::runtime_error("full powers failed");
        for (long j = 0; j < count; ++j) {
            ZZ p;
            if (!(std::cin >> p) || p <= 1 || G % p != 0) throw std::runtime_error("bad index");
            const Powers v = power_pair(G/p, modulus);
            if (IsOne(v.x) || IsOne(v.translate) || v.x == v.translate)
                throw std::runtime_error("nonprimitive orbit member");
            const GF2X den = MulMod(v.x, v.translate, modulus);
            const GF2X u = cubic_power(G/p, 2, modulus), w = cubic_power(G/p, 1, modulus);
            if (u == den || w == den) throw std::runtime_error("nonprimitive point in affine span");
            std::cout << n << ' ' << NumBits(p) << ' ' << weight(v.x) << ' '
                      << weight(v.translate) << ' ' << weight(v.x + v.translate) << ' '
                      << weight(den + u) << ' ' << weight(den + w) << ' ' << weight(u + w) << '\n';
        }
    }
    if (!std::cin.eof()) throw std::runtime_error("malformed input");
}
