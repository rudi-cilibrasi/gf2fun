// Find every height-at-most-205 rational Frobenius map in the sparse census.
// Input is an ordered list of three interior taps per reciprocal representative.
// Output records the support index, Frobenius shift and rational height.
// Compile with C++17, NTL, GMP and OpenMP, for example with -O3 -march=native.
#include "power_traces_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace NTL;
using sparse_traces_1229::degree;
using sparse_traces_1229::pentanomial;
using sparse_traces_1229::Taps;
using Word = std::uint64_t;
constexpr int height = 205;
constexpr int retained_degree = 2*height+22;
constexpr int discarded = degree-retained_degree;
using Leading = std::array<Word, retained_degree/64+1>;

Leading leading_part(const GF2X& p) {
    static_assert(NTL_BITS_PER_LONG == 64, "this packed sieve requires 64-bit NTL words");
    Leading result{};
    for (int k = 0; k < static_cast<int>(result.size()); ++k) {
        int offset = discarded/64+k;
        if (offset < p.xrep.length()) result[k] = p.xrep[offset] >> (discarded%64);
        if (offset+1 < p.xrep.length()) result[k] |= p.xrep[offset+1] << (64-discarded%64);
    }
    return result;
}

int leading_degree(const Leading& p, int upper) {
    for (int i = upper/64; i >= 0; --i)
        if (p[i]) return 64*i + 63-__builtin_clzll(p[i]);
    return -1;
}

void cancel_leading(Leading& a, int degree_a, const Leading& b, int difference) {
    int offset = difference/64, shift = difference%64;
    if (shift == 0) {
        for (int i = degree_a/64; i >= offset; --i) a[i] ^= b[i-offset];
    } else {
        for (int i = degree_a/64; i > offset; --i)
            a[i] ^= (b[i-offset] << shift) | (b[i-offset-1] >> (64-shift));
        a[offset] ^= b[0] << shift;
    }
}

// Truncating f and v loses fewer than h leading coefficients of a relation
// B*v-Q*f=A. A relation implies a truncated remainder of degree below h.
bool survives(Leading modulus, Leading value) {
    Leading* previous = &modulus;
    Leading* current = &value;
    int a = retained_degree, b = leading_degree(value, retained_degree);
    while (b >= retained_degree-height) {
        while (a >= b) {
            cancel_leading(*previous, a, *current, a-b);
            a = leading_degree(*previous, a);
        }
        std::swap(a, b);
        std::swap(previous, current);
    }
    return b < height;
}

int recover(const GF2X& f, const GF2X& v, GF2X& numerator, GF2X& denominator) {
    GF2X previous = f, current = v, previous_multiplier, multiplier(1);
    while (deg(current) > height) {
        GF2X quotient, remainder;
        DivRem(quotient, remainder, previous, current);
        previous = current;
        current = remainder;
        GF2X next = previous_multiplier + quotient*multiplier;
        previous_multiplier = multiplier;
        multiplier = next;
        if (deg(multiplier) > height) return -1;
    }
    if (!IsOne(GCD(current, multiplier)) || (multiplier*v)%f != current)
        throw std::logic_error("failed rational reconstruction");
    numerator = current;
    denominator = multiplier;
    return std::max(deg(current), deg(multiplier));
}

void controls(const GF2X& f) {
    GF2X a, b;
    for (int i : {0, 3, height-1}) SetCoeff(a, i);
    for (int i : {0, 5, 21, height}) SetCoeff(b, i);
    if (!IsOne(GCD(a, b))) throw std::logic_error("planted fraction must be reduced");
    auto value = MulMod(a, InvMod(b,f), GF2XModulus(f));
    GF2X recovered_a, recovered_b;
    if (!survives(leading_part(f), leading_part(value)) ||
        recover(f, value, recovered_a, recovered_b) != height ||
        a != recovered_a || b != recovered_b)
        throw std::logic_error("lost a planted boundary relation");
}

struct Hit { int shift, size; };
}

int main() {
    using namespace NTL;
    std::vector<Taps> rows;
    Taps taps;
    while (std::cin >> taps[0] >> taps[1] >> taps[2]) {
        if (!(0 < taps[0] && taps[0] < taps[1] && taps[1] < taps[2] && taps[2] < degree)) return 2;
        rows.push_back(taps);
    }
    if (!std::cin.eof() || rows.empty()) return 2;
    controls(pentanomial(rows[0]));
    std::vector<std::vector<Hit>> all(rows.size());
    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < static_cast<int>(rows.size()); ++i) {
        auto f = pentanomial(rows[i]);
        auto prefix = leading_part(f);
        GF2XModulus field(f);
        GF2X value;
        SetCoeff(value, 1);
        for (int j = 0; j < degree; ++j) {
            // Before shift ten the unreduced power has degree at most 512.
            // Multiplying by any allowed denominator still has degree below n.
            if (j >= 10 && survives(prefix, leading_part(value))) {
                GF2X a, b;
                int size = recover(f, value, a, b);
                if (size >= 0) all[i].push_back({j, size});
            }
            SqrMod(value, value, field);
        }
        if (!IsX(value)) throw std::logic_error("incomplete Frobenius orbit");
    }
    for (int i = 0; i < static_cast<int>(rows.size()); ++i)
        for (auto hit : all[i]) std::cout << i << ' ' << hit.shift << ' ' << hit.size << '\n';
    std::cout << "TOTAL " << rows.size() << '\n';
}
