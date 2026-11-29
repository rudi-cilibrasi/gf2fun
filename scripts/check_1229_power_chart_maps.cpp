// Find separable rational maps of height <= 48 from r^u to (r^v)^(2^k).
// Compile with C++17, NTL, GMP and OpenMP. Input is the sparse support census.
#include "power_traces_1229.hpp"
#include <NTL/GF2X.h>
#include <iostream>
#include <string>

namespace {
using namespace NTL;
using namespace sparse_traces_1229;
constexpr int height = 48;
static_assert(NTL_BITS_PER_LONG == 64, "the projection uses 64-bit NTL words");

Word window(const GF2X& value, int offset) {
    int word = offset / 64, shift = offset % 64;
    Word lo = word < value.xrep.length() ? value.xrep[word] : 0;
    Word hi = word + 1 < value.xrep.length() ? value.xrep[word + 1] : 0;
    return shift ? (lo >> shift) | (hi << (64 - shift)) : lo;
}

bool projected_dependence(const GF2X& value, int u, int start) {
    std::array<Word, 64> pivots{};
    for (int j = 0; j <= height; ++j) {
        Word column = window(value, start - u*j);
        while (column) {
            int bit = __builtin_ctzll(column);
            if (!pivots[bit]) {
                pivots[bit] = column;
                break;
            }
            column ^= pivots[bit];
        }
        if (!column) return true;
    }
    return false;
}

Word mask(const GF2X& p) {
    if (deg(p) > height) throw std::logic_error("map exceeds the height limit");
    return window(p, 0);
}

struct Hit { int u, v, k; Word a, b; };

void recover(const GF2X& value, const GF2X& f, int u, int v, int k,
             std::vector<Hit>& hits) {
    std::array<GF2X, degree> pivots, denominators;
    GF2X column = value;
    for (int j = 0; j <= height; ++j) {
        GF2X residual = column, denominator(j, 1);
        // Quotient out the allowed numerator monomials 1, X^u, ..., X^(hu).
        for (int i = 0; i <= height; ++i) SetCoeff(residual, u*i, 0);
        while (!IsZero(residual)) {
            int lead = deg(residual);
            if (IsZero(pivots[lead])) {
                pivots[lead] = residual;
                denominators[lead] = denominator;
                break;
            }
            residual += pivots[lead];
            denominator += denominators[lead];
        }
        if (IsZero(residual)) {
            GF2X evaluated_denominator, numerator, evaluated_numerator;
            for (int i = 0; i <= deg(denominator); ++i)
                if (IsOne(coeff(denominator, i))) SetCoeff(evaluated_denominator, u*i);
            GF2X product = (evaluated_denominator*value) % f;
            for (int i = 0; i <= height; ++i) {
                if (IsOne(coeff(product, u*i))) {
                    SetCoeff(numerator, i);
                    SetCoeff(evaluated_numerator, u*i);
                }
            }
            if (product != evaluated_numerator || IsZero(evaluated_denominator))
                throw std::logic_error("invalid reconstructed relation");
            GF2X common = GCD(numerator, denominator);
            numerator /= common;
            denominator /= common;
            // Two solutions of height h agree identically since 2hu < degree.
            if (!IsZero(diff(numerator)) || !IsZero(diff(denominator)))
                hits.push_back({u, v, k, mask(numerator), mask(denominator)});
            return;
        }
        LeftShift(column, column, u);
        rem(column, column, f);
    }
}

std::vector<Hit> search(Taps taps, bool self) {
    GF2X f = pentanomial(taps);
    GF2XModulus field(f);
    std::array<int, 5> support{0, taps[0], taps[1], taps[2], degree};
    int gap = 0;
    for (int i = 1; i < 4; ++i)
        if (support[i + 1] - support[i] > support[gap + 1] - support[gap]) gap = i;
    int start = support[gap + 1] - 64;
    if (start - 5*height <= support[gap]) throw std::logic_error("projection overlaps a tap");
    std::vector<Hit> hits;
    for (int v = self ? 3 : 1; v <= (self ? 5 : 15); v += 2) {
        GF2X value(v, 1);
        for (int k = 1; k <= (self ? degree - 1 : 48); ++k) {
            SqrMod(value, value, field);
            // For self maps below shift six, Y^(2^k) already has height <= 48.
            if (k < (self ? 6 : 7)) continue;
            for (int u : {1, 3, 5}) {
                if (self && u != v) continue;
                if (projected_dependence(value, u, start))
                    recover(value, f, u, v, k, hits);
            }
        }
        if (self && SqrMod(value, field) != GF2X(v, 1))
            throw std::logic_error("incomplete Frobenius orbit");
    }
    return hits;
}
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "self" && std::string(argv[1]) != "cross")) {
        std::cerr << "Usage: check_1229_power_chart_maps {self|cross} < taps.txt\n";
        return 2;
    }
    bool self = std::string(argv[1]) == "self";
    std::vector<Taps> rows;
    Taps taps;
    while (std::cin >> taps[0] >> taps[1] >> taps[2]) {
        if (!(0 < taps[0] && taps[0] < taps[1] && taps[1] < taps[2] && taps[2] < degree))
            return 2;
        rows.push_back(taps);
    }
    if (!std::cin.eof() || rows.empty()) return 2;
    std::vector<std::vector<Hit>> results(rows.size());
    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < int(rows.size()); ++i) results[i] = search(rows[i], self);
    for (size_t i = 0; i < rows.size(); ++i) {
        for (auto hit : results[i]) {
            for (int tap : rows[i]) std::cout << tap << ' ';
            std::cout << hit.v << ' ' << hit.k << ' ' << hit.u << ' '
                      << hit.a << ' ' << hit.b << '\n';
        }
    }
    std::cout << "TOTAL " << rows.size() << '\n';
}
