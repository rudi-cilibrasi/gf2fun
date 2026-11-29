// Input: one decimal absolute-degree-100 polynomial mask per line.
// Output: the rank over F_1024 of Hermitian quadratic forms at each place.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

static GF2X polynomial(const ZZ& mask) {
    GF2X f;
    for (long i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(f, i);
    return f;
}

static long hermitian_rank(const GF2X& f) {
    if (deg(f) != 100 || !IterIrredTest(f))
        throw std::runtime_error("invalid quintic norm");
    const GF2XModulus modulus(f);
    const GF2X x = polynomial(ZZ(2));
    const GF2X r = MulMod(polynomial(ZZ(37)), InvMod(polynomial(ZZ(10)), f), modulus);
    const ZZ projection = ((ZZ(1) << 100) - 1) / ((ZZ(1) << 20) - 1);
    GF2X u, conjugate, v;
    for (ZZ trial(2);; ++trial) {
        u = PowerMod(polynomial(trial), projection, modulus);
        conjugate = PowerMod(u, 1024, modulus);
        if (u == conjugate) continue;
        v = MulMod(u, conjugate, modulus);
        if (PowerMod(v, 32, modulus) != v && PowerMod(v, 4, modulus) != v) break;
    }
    std::array<std::array<GF2X, 3>, 3> products;
    for (long i = 0; i < 3; ++i)
        for (long j = 0; j < 3; ++j)
            products[i][j] = MulMod(PowerMod(r, i, modulus), PowerMod(x, j, modulus), modulus);
    std::vector<GF2X> columns;
    for (long i = 0; i < 3; ++i) {
        columns.push_back(products[i][i]);
        for (long j = 0; j < i; ++j) {
            columns.push_back(products[i][j] + products[j][i]);
            columns.push_back(MulMod(u, products[i][j], modulus) +
                              MulMod(conjugate, products[j][i], modulus));
        }
    }
    std::array<GF2X, 100> pivots;
    long rank = 0;
    for (GF2X column : columns) {
        for (long j = 0; j < 10; ++j) {
            GF2X w = column;
            while (!IsZero(w) && !IsZero(pivots[deg(w)])) w += pivots[deg(w)];
            if (!IsZero(w)) {
                pivots[deg(w)] = w;
                ++rank;
            }
            column = MulMod(column, v, modulus);
        }
    }
    if (rank % 10) throw std::runtime_error("rank inconsistent with F_1024-linearity");
    return rank / 10;
}

int main() {
    ZZ mask;
    while (std::cin >> mask)
        std::cout << mask << " " << hermitian_rank(polynomial(mask)) << "\n";
}
