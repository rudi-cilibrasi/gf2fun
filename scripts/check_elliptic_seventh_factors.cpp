// g++ -std=c++17 -O3 check_elliptic_seventh_factors.cpp -lntl -o factors
// Read v,w in little-endian coefficient order. Recover the factors of F(Y^7).
#include <NTL/GF2X.h>
#include <array>
#include <iostream>
#include <stdexcept>
using namespace NTL;

constexpr long n = 262146;

GF2X read_element() {
    std::array<unsigned char, (n+7)/8> data;
    if (!std::cin.read(reinterpret_cast<char*>(data.data()), data.size()))
        throw std::runtime_error("incomplete field element");
    auto v = GF2XFromBytes(data.data(), data.size());
    if (deg(v) >= n) throw std::runtime_error("invalid field element");
    return v;
}

// The binary binomial transform computes v(X+1) by summing over supermasks.
GF2X substitute(const GF2X& v) {
    std::array<unsigned char, n> a{};
    for (long j = 0; j < n; ++j) a[j] = IsOne(coeff(v, j));
    for (long bit = 1; bit < n; bit *= 2)
        for (long j = bit; j < n; ++j)
            if (j & bit) a[j-bit] ^= a[j];
    GF2X out;
    for (long j = 0; j < n; ++j) if (a[j]) SetCoeff(out, 7*j);
    return out;
}

int main() {
    GF2X f, source, y;
    for (long i : {0L, 3L, n}) SetCoeff(f, i);
    for (long i : {0L, 1L, 3L, n-2, n}) SetCoeff(source, 7*i);
    SetCoeff(y, 1);
    GF2X v = read_element(), w = read_element();
    GF2XModulus mod(f);
    if (PowerMod(v, 7, mod) != y+1 || IsOne(w) || !IsOne(PowerMod(w, 7, mod)))
        throw std::runtime_error("incorrect seventh powers");
    GF2X total(1);
    for (int i = 0; i < 7; ++i) {
        auto factor = GCD(source, y+substitute(v));
        if (deg(factor) != n) throw std::runtime_error("incorrect degree");
        std::cout << weight(factor) << std::endl;
        total *= factor;
        v = MulMod(v, w, mod);
    }
    if (total != source) throw std::runtime_error("incorrect product");
}
