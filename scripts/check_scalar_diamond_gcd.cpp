// Read the rows left by the degree test in check_scalar_diamond.py.
#include <NTL/GF2X.h>
#include <array>
#include <cstdlib>
#include <string>
#include <iostream>
#include <vector>
#include <cstdio>
using namespace NTL;

GF2X relation(long t) {
    long h = std::abs(t);
    GF2X f;
    for (long k = h; k; k = (k-1)&h) SetCoeff(f,k);
    SetCoeff(f,0);
    if (t < 0) {
        f += (f << h);
        f += GF2X(h,1);
    } else {
        SetCoeff(f,0,0);
        SetCoeff(f,h,0);
    }
    if (IsZero(f)) std::abort();
    return f;
}

// Restrict to simultaneous roots of X^m+1 and (X+1)^m+1.
GF2X subgroup(GF2X g, long m) {
    if (deg(g) < 1) return g;
    g = GCD(g,PowerXMod(m,GF2XModulus(g))+1);
    if (deg(g) < 1) return g;
    GF2X x;
    SetX(x);
    GF2XModulus f(g);
    return GCD(g,PowerMod((x+1)%f,m,f)+1);
}

long exact_degree(GF2X g, long m) {
    g = subgroup(g,m);
    long rest = m;
    for (long q = 3; rest > 1 && deg(g); q += 2) {
        if (q*q > rest) q = rest;
        if (rest%q) continue;
        while (rest%q == 0) rest /= q;
        g /= subgroup(g,m/q);
    }
    return deg(g);
}

int main(int argc, char** argv) {
    bool exact = argc == 2 && std::string(argv[1]) == "--exact";
    if (argc != 1 && !exact) return 2;
    std::vector<std::array<long,4>> rows;
    long p,m,x,y;
    while (std::cin >> p >> m >> x >> y) rows.push_back({p,m,x,y});
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < int(rows.size()); ++i) {
        auto [degree, order, a, b] = rows[i];
        GF2X g = GCD(relation(a),relation(b));
        std::printf("%ld %ld %ld\n",degree,order,exact ? exact_degree(g,order) : deg(g));
        std::fflush(stdout);
    }
}
