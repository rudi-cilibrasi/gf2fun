// Compare one-pole rational images of degree at most eight with small signed
// powers of every sparse root, allowing arbitrary Frobenius conjugacy.
// Build with -O3 -march=native -std=c++17 -fopenmp -lntl -lgmp.
#include "power_traces_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>

namespace {
using namespace NTL;
using namespace sparse_traces_1229;
constexpr int height = 8, bound = 4095, width = 32;
using ProbeList = std::array<int, width>;
using Signature = std::uint32_t;
using Power = std::pair<Signature, int>;

ProbeList probes() {
    ProbeList result{};
    int next = 0;
    for (int high : {10, 11, 9, 8})
        for (int low = 1; low < high && next < width; ++low)
            result[next++] = (1 << high) + (1 << low) + 1;
    for (int i = 0; i < 4; ++i)
        result[width-1-i] = std::array<int,4>{1231,1879,1999,1475}[i];
    return result;
}

struct PolynomialImage {
    int mask;
    GF2X polynomial;
    std::array<std::vector<int>, width> moments;
};

std::vector<PolynomialImage> images(const ProbeList& probes) {
    std::vector<PolynomialImage> result;
    for (int mask = 2; mask < (2 << height); ++mask) {
        if (!(mask & 0xaaaa)) continue; // derivative zero
        PolynomialImage image;
        image.mask = mask;
        for (int i = 0; (mask >> i) != 0; ++i)
            if ((mask >> i) & 1) SetCoeff(image.polynomial, i);
        for (int j = 0; j < width; ++j) {
            GF2X expanded;
            power(expanded, image.polynomial, probes[j]);
            std::set<int> indices;
            for (int i = 0; i <= deg(expanded); ++i) {
                if (!IsOne(coeff(expanded,i))) continue;
                int odd = i == 0 ? 0 : i >> __builtin_ctz(i);
                if (!indices.erase(odd)) indices.insert(odd);
            }
            image.moments[j].assign(indices.begin(), indices.end());
        }
        result.push_back(std::move(image));
    }
    return result;
}

GF2X inverse_translate_traces(Taps taps, int limit) {
    // The reciprocal of the minimal polynomial of 1/(1+r) is f(1+T).
    GF2X denominator;
    for (int e : {0, taps[0], taps[1], taps[2], degree}) {
        for (int term = e; ; term = (term-1)&e) {
            SetCoeff(denominator, term, coeff(denominator,term)+1);
            if (term == 0) break;
        }
    }
    return MulTrunc(diff(denominator)<<1, InvTrunc(denominator,limit+1), limit+1);
}

int exact(Taps taps, const GF2X& p, int chart, int odd_exponent) {
    GF2XModulus field(pentanomial(taps));
    GF2X value = p;
    if (chart) {
        GF2X x;
        SetX(x);
        value = CompMod(p, InvMod(x+1,field.val()), field);
    }
    auto trial = PowerXMod(to_ZZ(std::abs(odd_exponent)), field);
    if (odd_exponent < 0) trial = InvMod(trial, field.val());
    for (int e : {3721, 6227, 8187, 13049})
        if (TraceMod(PowerMod(value,e,field),field.val()) != TraceMod(PowerMod(trial,e,field),field.val()))
            return -1;
    for (int shift = 0; shift < degree; ++shift) {
        if (value == trial) return shift;
        SqrMod(trial, trial, field);
    }
    return -1;
}
}

int main() {
    using namespace NTL;
    std::vector<Taps> rows;
    Taps taps;
    while (std::cin >> taps[0] >> taps[1] >> taps[2]) {
        if (!(0 < taps[0] && taps[0] < taps[1] && taps[1] < taps[2] && taps[2] < degree)) return 2;
        rows.push_back(taps);
        rows.push_back(reciprocal(taps));
    }
    if (!std::cin.eof() || rows.empty()) return 2;
    const auto tests = probes();
    const auto maps = images(tests);
    const int max_probe = *std::max_element(tests.begin(),tests.end()), limit = height*max_probe;
    using Hit = std::array<int, 5>;
    std::vector<std::vector<Hit>> hits(rows.size());
    long preliminary = 0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:preliminary)
    for (int first = 0; first < static_cast<int>(rows.size()); first += 64) {
        int lanes = std::min(64, static_cast<int>(rows.size())-first);
        std::array<std::vector<Word>,2> moments{std::vector<Word>(limit+1),std::vector<Word>(limit+1)};
        moments[0][0] = moments[1][0] = ~Word(0);
        std::vector<std::vector<Power>> powers(lanes);
        for (int lane = 0; lane < lanes; ++lane) {
            Traces traces(reciprocal(rows[first+lane]));
            traces.extend(bound*max_probe);
            auto transformed = inverse_translate_traces(rows[first+lane],limit);
            for (int i = 1; i <= limit; i += 2) {
                moments[0][i] |= traces.bit(i) << lane;
                moments[1][i] |= Word(IsOne(coeff(transformed,i))) << lane;
            }
            for (int m = 1; m <= bound; m += 2) {
                Signature key = 0;
                for (int j = 0; j < width; ++j) key |= Signature(traces.bit(m*tests[j])) << j;
                powers[lane].emplace_back(key,m);
            }
            std::sort(powers[lane].begin(),powers[lane].end());
        }
        for (int chart = 0; chart < 2; ++chart) for (const auto& map : maps) {
            if (!chart && !(map.mask & (map.mask-1))) continue;
            std::array<Word,width> column{};
            for (int j = 0; j < width; ++j)
                for (int e : map.moments[j]) column[j] ^= moments[chart][e];
            for (int lane = 0; lane < lanes; ++lane) {
                Signature key = 0;
                for (int j = 0; j < width; ++j) key |= Signature((column[j] >> lane)&1) << j;
                for (int sign : {1,-1}) {
                    const auto& table = powers[sign > 0 ? lane : (lane^1)];
                    auto it = std::lower_bound(table.begin(),table.end(),Power{key,0});
                    while (it != table.end() && it->first == key) {
                        ++preliminary;
                        int m = sign*it->second, row = first+lane;
                        int shift = exact(rows[row],map.polynomial,chart,m);
                        if (shift >= 0) hits[row].push_back({row,chart,map.mask,m,shift});
                        ++it;
                    }
                }
            }
        }
    }
    for (auto& row : hits) {
        std::sort(row.begin(),row.end());
        for (auto h : row)
            std::cout << h[0] << ' ' << h[1] << ' ' << h[2] << ' ' << h[3] << ' ' << h[4] << '\n';
    }
    std::cout << "TOTAL " << rows.size() << ' ' << maps.size() << ' ' << preliminary << '\n';
}
