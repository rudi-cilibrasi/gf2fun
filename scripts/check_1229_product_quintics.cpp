// Verify quintic targets and residual degree bounds without expanding the 1025 source members.
// Build with g++ -O3 -std=c++17 check_1229_product_quintics.cpp -lntl -lgmp
#include <NTL/GF2EX.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <stdexcept>
using namespace NTL;

static GF2E element(long x) {
    if (x < 0 || x >= (1L << 20)) throw std::invalid_argument("bad field element");
    GF2X f;
    for (int i = 0; i < 20; ++i) if (x >> i & 1) SetCoeff(f, i);
    return to_GF2E(f);
}


static GF2X binary_norm(GF2EX f) {
    if (IsZero(f)) throw std::invalid_argument("zero member");
    MakeMonic(f);
    GF2EX product;
    set(product);
    for (int j = 0; j < 20; ++j) {
        product *= f;
        for (long i = 0; i < deg(f); ++i) sqr(f[i], f[i]);
    }
    GF2X result;
    for (long i = 0; i <= deg(product); ++i) {
        if (IsOne(product[i])) SetCoeff(result, i);
        else if (!IsZero(product[i])) throw std::logic_error("nonbinary norm");
    }
    return result;
}

static GF2EX lift(const GF2EX& f) {
    GF2EX h0, h1, out;
    for (long j : {0, 2, 5}) SetCoeff(h0, j);
    for (long j : {1, 3}) SetCoeff(h1, j);
    for (long i = 0; i <= 4; ++i)
        out += coeff(f, i) * power(h0, i) * power(h1, 4-i);
    return out;
}

static GF2EX bar(GF2EX f) {
    for (long i = 0; i <= deg(f); ++i)
        for (int j = 0; j < 10; ++j) sqr(f[i], f[i]);
    return f;
}

static void check(const ZZ& mask, const GF2EX& a, const GF2EX& b) {
    if (deg(a) != 4 || b != bar(b) || !IsOne(GCD(a,b)))
        throw std::logic_error("invalid source");
    GF2EX f = lift(a)*bar(b) + lift(b)*bar(a);
    if (deg(f) < 5) throw std::logic_error("small compact");
    MakeMonic(f);
    GF2EX x, y;
    SetX(x);
    y = x;
    GF2EXModulus modulus(f);
    for (int j = 1; j <= 120; ++j) {
        SqrMod(y, y, modulus);
        if (j != 80 && j != 120) continue;
        // Remove every irreducible whose relative degree divides 4 or 6.
        GF2EX h = GCD(f,y+x);
        while (deg(h) > 0) {
            f /= h;
            if (deg(f) < 5) throw std::logic_error("missing target");
            h = GCD(f,h);
        }
    }
    if (deg(f) != 5 || NumBits(mask) != 101) throw std::logic_error("wrong degree");
    unsigned char bytes[13];
    BytesFromZZ(bytes,mask,13);
    if (binary_norm(f) != GF2XFromBytes(bytes,13))
        throw std::logic_error("wrong target");
}

int main() try {
    GF2X modulus;
    for (int j : {0, 3, 20}) SetCoeff(modulus,j);
    GF2E::init(modulus);
    ZZ mask;
    long count = 0;
    while (std::cin >> mask) {
        GF2EX a,b;
        long c;
        for (long i = 0; i <= 4; ++i) {
            if (!(std::cin >> c)) throw std::logic_error("missing numerator");
            SetCoeff(a,i,element(c));
        }
        SetCoeff(b,1);
        for (long i : {0,2,3}) {
            if (!(std::cin >> c)) throw std::logic_error("missing denominator");
            SetCoeff(b,i,element(c));
        }
        check(mask,a,b);
        ++count;
    }
    std::cout << count << "\n";
}
catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
