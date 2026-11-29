// Compiled as a shared library by the command in the Python driver.
#include <NTL/GF2XFactoring.h>
#include <array>
#include <cstdint>
#include <cstring>
#include "power_traces_1229.hpp"

namespace {
using namespace NTL;
using namespace sparse_traces_1229;
constexpr int row_bytes = 160;

bool lift(const GF2X& sparse, unsigned char* output, bool verify_composition) {
    GF2XModulus field(sparse);
    GF2X root(1, 1), power = root, half_trace = root;
    for (int i = 1; i <= degree / 2; ++i) {
        SqrMod(power, power, field);
        SqrMod(power, power, field);
        half_trace += power;
    }
    GF2X trace = SqrMod(half_trace, field) + half_trace + root;
    if (deg(trace) > 0) return false;
    GF2X w = half_trace + trace;
    if (SqrMod(w, field) + w != root + trace || !IsZero(TraceMod(w, field))) return false;
    GF2X minimal = IrredPolyMod(w, field);
    if (deg(minimal) != degree || (verify_composition && !IsZero(CompMod(minimal, w, field)))) return false;
    BytesFromGF2X(output, minimal, row_bytes);
    return true;
}
}

extern "C" int lift_pentanomials(const std::int32_t* taps, int n, unsigned char* rows) {
    int errors = 0;
#pragma omp parallel for reduction(+:errors) schedule(dynamic, 24)
    for (int i = 0; i < 2*n; ++i) {
        int j = i / 2;
        Taps support{taps[3*j], taps[3*j+1], taps[3*j+2]};
        if (i % 2) support = reciprocal(support);
        errors += !lift(pentanomial(support), rows + std::size_t(i)*row_bytes, i % 9973 == 0);
    }
    return errors;
}

extern "C" int lift_control(const unsigned char* modulus, unsigned char* result) {
    return lift(GF2XFromBytes(modulus, row_bytes), result, true) ? 0 : 1;
}

// Evaluate a dense binary polynomial by XORing one small-field lookup per byte.
extern "C" void evaluate_lifts(const unsigned char* rows, const std::int64_t* indices,
                               int n, const std::uint16_t* table, std::uint16_t* values) {
#pragma omp parallel for if(n > 10000) schedule(static)
    for (int i = 0; i < n; ++i) {
        const unsigned char* row = rows + row_bytes*(indices ? indices[i] : std::int64_t(i));
        std::uint16_t value = 0;
        for (int j = 0; j < (degree + 8)/8; ++j) value ^= table[256*j + row[j]];
        values[i] = value;
    }
}

// Check the defining factorization over the binary polynomial ring, independently
// of the half-trace field arithmetic. Lucas' theorem gives the substitution T+1
// by successive binary digit steps on the coefficient vector.
extern "C" int verify_lifts(const std::int32_t* taps, int n, const unsigned char* rows) {
    std::array<std::array<GF2X, degree+1>, 2> powers;
    for (int c = 0; c <= 1; ++c) {
        powers[c][0] = 1;
        GF2X chart(2,1);
        SetCoeff(chart,1);
        SetCoeff(chart,0,c);
        for (int i = 1; i <= degree; ++i) powers[c][i] = powers[c][i-1] * chart;
    }
    int errors = 0;
#pragma omp parallel for reduction(+:errors) schedule(static)
    for (int i = 0; i < 2*n; ++i) {
        const unsigned char* row = rows + std::int64_t(i)*row_bytes;
        GF2X g = GF2XFromBytes(row,row_bytes);
        std::array<unsigned char, 256> translated{};
        std::memcpy(translated.data(),row,row_bytes);
        for (auto& b : translated) {
            b ^= (b & 0xaa) >> 1;
            b ^= (b & 0xcc) >> 2;
            b ^= b >> 4;
        }
        for (int width = 1; width < int(translated.size()); width *= 2) {
            for (int start = 0; start < int(translated.size()); start += 2*width)
                for (int j = 0; j < width; ++j) translated[start+j] ^= translated[start+width+j];
        }
        int k = i / 2;
        Taps support{taps[3*k], taps[3*k+1], taps[3*k+2]};
        if (i % 2) support = reciprocal(support);
        int trace = support[2] == degree-1;
        const auto& p = powers[trace];
        auto target = p[degree] + p[support[0]] + p[support[1]] + p[support[2]] + 1;
        if (deg(g) != degree || IsOne(coeff(g,degree-1))
            || g*GF2XFromBytes(translated.data(),translated.size()) != target) ++errors;
    }
    return errors;
}
