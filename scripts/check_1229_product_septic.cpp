// Expand the q+1 source members of a pencil over GF(2^20) and factor their binary norms.
// Build with g++ -O3 -std=c++17 check_1229_product_septic.cpp -lntl -lgmp
#include <NTL/GF2EX.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace NTL;

static GF2E element(long x) {
    if (x < 0 || x >= (1L << 20)) throw std::invalid_argument("bad field element");
    GF2X f;
    for (int i = 0; i < 20; ++i) if (x >> i & 1) SetCoeff(f, i);
    return to_GF2E(f);
}

static GF2EX read_poly() {
    long n, x;
    if (!(std::cin >> n) || n < 0 || n > 6) throw std::invalid_argument("bad degree");
    GF2EX p;
    for (long i = 0; i <= n; ++i) {
        if (!(std::cin >> x)) throw std::invalid_argument("truncated polynomial");
        SetCoeff(p, i, element(x));
    }
    if (deg(p) != n) throw std::invalid_argument("bad leading coefficient");
    return p;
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

int main() {
    GF2X modulus;
    for (long i : {20, 3, 0}) SetCoeff(modulus, i);
    GF2E::init(modulus);
    std::vector<GF2E> line(1);
    GF2E generator = power(element(2), 1025), v;
    set(v);
    for (int i = 0; i < 1023; ++i) {
        if (i && IsOne(v)) throw std::logic_error("short scalar cycle");
        line.push_back(v);
        v *= generator;
    }
    if (!IsOne(v)) throw std::logic_error("wrong scalar field");
    long count;
    if (!(std::cin >> count) || count <= 0) return 1;
    for (long i = 0; i < count; ++i) {
        GF2EX a = read_poly(), b = read_poly();
        std::map<ZZ, long> factors;
        auto visit = [&](const GF2EX& member) {
            GF2X norm = binary_norm(member), check(1);
            auto parts = CanZass(norm);
            for (long j = 0; j < parts.length(); ++j) {
                const auto& f = parts[j].a;
                long e = parts[j].b;
                check *= power(f, e);
                unsigned char bytes[16];
                BytesFromGF2X(bytes, f, 16);
                factors[ZZFromBytes(bytes, 16)] += e;
            }
            if (check != norm) throw std::logic_error("incomplete factorization");
        };
        visit(b);
        for (const auto& t : line) visit(a+t*b);
        std::cout << i << ' ' << factors.size() << '\n';
        for (const auto& [p, e] : factors) std::cout << p << ' ' << e << '\n';
    }
}
