// Independent checks of the binary norms of all compact polynomials.
// c++ -O3 -std=c++17 -fopenmp scripts/check_1229_q256_paired_ntl.cpp -lntl -lgmp
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include "q256_bulk_rows.hpp"
using namespace NTL;
using B = unsigned char;
using P = std::array<B, 113>;
using Mask = uint64_t;
B table[256][256];

P multiply(const P &a, const P &b, int m, int n) {
    P out{};
    for (int i = 0; i <= m; i++)
        if (a[i])
            for (int j = 0; j <= n; j++)
                out[i + j] ^= table[a[i]][b[j]];
    return out;
}

GF2X compact(uint32_t code) {
    B a = code >> 24, b = code >> 16, c = code >> 8, d = code;
    P u{B(a ^ b), 1, 0}, v{table[a][a], 0, 1};
    // The supplementary chart uses 255 for infinity.
    if (a == 255) {
        B r = 0;
        while (r < 255 && table[b][r] != 1)
            ++r;
        if (table[b][r] != 1)
            throw std::runtime_error("zero scale");
        u = {1, 0, 0};
        v = {0, r, 1};
    }
    P h{1, 1, 1, 0, 0, 1, 1}, l{0, 0, 1};
    P h2 = multiply(h, h, 6, 6), l2 = multiply(l, l, 2, 2), hl = multiply(h, l, 6, 2);
    P f{};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            B z = table[d][table[u[i]][u[j]]] ^ table[v[i]][v[j]] ^
                  table[c][table[u[i]][v[j]] ^ table[v[i]][u[j]]];
            const P &basis = i == 0 ? l2 : i == 1 ? hl : h2;
            for (int k = 0; k <= 12; k++)
                f[k + j] ^= table[z][basis[k]];
        }
    for (int n = 14; n <= 56; n *= 2) {
        P g = f;
        for (int i = 0; i <= n; i++)
            for (int j = 0; j < n / 14; j++)
                g[i] = table[g[i]][g[i]];
        f = multiply(f, g, n, n);
    }
    GF2X out;
    for (int j = 0; j <= 112; j++) {
        if (f[j] > 1)
            throw std::runtime_error("coefficient outside binary field");
        if (f[j])
            SetCoeff(out, j);
    }
    return out;
}

Mask bits(const GF2X &p) {
    if (deg(p) != 32)
        throw std::runtime_error("unsupported residual factor");
    Mask v = 0;
    for (int i = 32; i >= 0; i--)
        v = 2 * v + IsOne(coeff(p, i));
    return v;
}
void strip_small(GF2X &f) {
    GF2X x(1, 1), v = x;
    GF2XModulus mod(f);
    for (int i = 1; i <= 24; i++) {
        SqrMod(v, v, mod);
        if (i == 16 || i == 24) {
            GF2X g = GCD(f, v + x);
            if (deg(g) > 0) {
                do {
                    f /= g;
                    g = GCD(f, g);
                } while (deg(g) > 0);
            }
        }
    }
}

void check_equation(const Equation &row) {
    GF2X f = compact(row.id);
    if (deg(f) != 112)
        throw std::runtime_error("invalid compact polynomial");
    for (uint32_t h : row.labels)
        if (h) {
            GF2X t(32, 1);
            for (int i = 0; i < 32; i++)
                if ((h >> i) & 1)
                    SetCoeff(t, i);
            if (!IterIrredTest(t) || !divide(f, f, t))
                throw std::runtime_error("invalid quartic");
        }
    strip_small(f);
    if (!IsOne(f))
        throw std::runtime_error("unsupported compact residual");
}

int main(int argc, char **argv) {
    bool extra = argc == 3 && std::string(argv[2]) == "--extra";
    if (argc != 2 && !extra)
        return 2;
    for (int i = 0; i < 256; i++)
        for (int j = 0; j < 256; j++) {
            unsigned p = 0;
            for (int k = 0; k < 8; k++)
                if (i >> k & 1)
                    p ^= j << k;
            for (int k = 14; k >= 8; k--)
                if (p >> k & 1)
                    p ^= 0x11b << (k - 8);
            table[i][j] = p;
        }
    std::vector<Equation> equations(extra ? 1135615 : 14671596);
    std::ifstream input(argv[1], std::ios::binary);
    if (!input.read((char *)equations.data(), equations.size() * sizeof(Equation)) ||
        input.peek() != EOF)
        return 3;
    long failed = 0;
#pragma omp parallel for schedule(dynamic, 128) reduction(+ : failed)
    for (size_t i = 0; i < equations.size(); i++) {
        try {
            check_equation(equations[i]);
        } catch (const std::exception &) {
            ++failed;
        }
    }
    if (failed) {
        std::cerr << failed << " invalid equations\n";
        return 8;
    }
    std::cout << "Verified " << equations.size() << " equations\n";
}
