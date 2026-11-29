// Build or verify the common-field coordinates of binary pentanomial roots.
// Input: fixed field and period masks, then a b c per reciprocal representative.
// Arguments: write|read, binary coordinate path, statistics path.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace NTL;
constexpr long degree = 1229;
constexpr std::size_t bytes = 160;
using Record = std::array<unsigned char, bytes>;
using CoordinatePair = std::array<Record, 2>;
using Taps = std::array<long, 3>;

GF2X polynomial(const ZZ& mask) {
    GF2X f;
    for (long i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(f, i);
    return f;
}

GF2X dickson(const GF2X& a, const ZZ& exponent, const GF2XModulus& field) {
    GF2X current, next = a;
    for (long i = NumBits(exponent)-1; i >= 0; --i) {
        auto odd = MulMod(current, next, field) + a;
        if (bit(exponent, i)) {
            SqrMod(next, next, field);
            current = odd;
        } else {
            SqrMod(current, current, field);
            next = odd;
        }
    }
    return current;
}

GF2X period(const GF2XModulus& field) {
    const ZZ exponent = (power2_ZZ(degree)+1)/2459;
    for (long mask = 2; ; mask += 2) {
        auto t = polynomial(to_ZZ(mask));
        auto trace = InvMod(SqrMod(t, field) + t + 1, field.val());
        auto a = dickson(trace, exponent, field);
        if (!IsZero(a)) return a;
    }
}

void encode(CoordinatePair& codes, const Taps& taps) {
    GF2X f;
    SetCoeff(f, degree);
    SetCoeff(f, 0);
    for (long tap : taps) SetCoeff(f, tap);
    GF2XModulus field(f);
    auto a = period(field);
    const auto trace = TraceVec(f);
    std::array<vec_GF2, 2> dual;
    for (auto& v : dual) v.SetLength(degree);
    GF2 trace_n(1);
    for (long tap : taps) trace_n += trace[tap];
    for (long i = 0; i < degree; ++i) {
        dual[0][i] = i+1 == degree ? trace_n : trace[i+1];
        dual[1][i] = i == 0 ? to_GF2(taps[0] == 1) : trace[i-1];
    }
    for (long j = 0; j < degree; ++j) {
        auto v = VectorCopy(a, degree);
        for (long k = 0; k < 2; ++k)
            if (IsOne(dual[k] * v)) codes[k][j/8] |= 1U << (j%8);
        SqrMod(a, a, field);
    }
}

GF2X decode(const Record& code, const std::vector<GF2X>& basis) {
    GF2X coefficients = GF2XFromBytes(code.data(), code.size()), value;
    if (deg(coefficients) >= degree) throw std::runtime_error("invalid coordinate padding");
    for (long i = 0; i <= deg(coefficients); ++i)
        if (IsOne(coeff(coefficients, i))) value += basis[i];
    return value;
}

struct Minimum {
    long degree_value = degree, degree_shift = 0, weight_value = degree+1, weight_shift = 0;
};

// The fixed field is shared by every orbit. Linearity reduces each square
// to lookups of the images of the 308 four-bit chunks of the input.
using Words = std::array<uint64_t, 20>;

Words packed(const GF2X& value) {
    Words result{};
    for (long i = 0; i < value.xrep.length(); ++i) result[i] = value.xrep[i];
    return result;
}

class FixedSquare {
    std::vector<std::array<Words, 16>> table;
public:
    explicit FixedSquare(const GF2XModulus& field) : table((degree+3)/4) {
        static_assert(NTL_BITS_PER_LONG == 64, "packed orbit analysis needs 64-bit NTL words");
        for (long i = 0; i < degree; ++i) {
            GF2X monomial;
            SetCoeff(monomial, i);
            Words square = packed(SqrMod(monomial, field));
            long bit = 1L << (i%4);
            auto& row = table[i/4];
            for (long j = 0; j < bit; ++j)
                for (long k = 0; k < 20; ++k) row[bit+j][k] = row[j][k] ^ square[k];
        }
    }
    Words operator()(const Words& input) const {
        Words result{};
        for (long i = 0; i < 20; ++i) {
            uint64_t value = input[i];
            long count = std::min(16L, (degree+3)/4-16*i);
            for (long j = 0; j < count; ++j) {
                const auto& partial = table[16*i+j][value&15];
                for (long k = 0; k < 20; ++k) result[k] ^= partial[k];
                value >>= 4;
            }
        }
        return result;
    }
};

Minimum analyze(const GF2X& root, const FixedSquare& square) {
    Words value = packed(root);
    Minimum minimum;
    for (long j = 0; j < degree; ++j) {
        long d = -1, w = 0;
        for (long i = 0; i < 20; ++i) {
            if (value[i]) d = 64*i + 63-__builtin_clzll(value[i]);
            w += __builtin_popcountll(value[i]);
        }
        if (d < minimum.degree_value) {
            minimum.degree_value = d;
            minimum.degree_shift = j;
        }
        if (w < minimum.weight_value) {
            minimum.weight_value = w;
            minimum.weight_shift = j;
        }
        value = square(value);
    }
    if (value != packed(root)) throw std::runtime_error("Frobenius orbit failed to close");
    return minimum;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::string mode = argv[1];
    if (mode != "read" && mode != "write") return 2;
    ZZ modulus_mask, period_mask;
    if (!(std::cin >> modulus_mask >> period_mask)) return 2;
    GF2X modulus = polynomial(modulus_mask);
    if (deg(modulus) != degree || !IterIrredTest(modulus)) return 2;
    GF2XModulus field(modulus);
    std::vector<GF2X> basis{polynomial(period_mask)};
    while (basis.size() < degree) basis.push_back(SqrMod(basis.back(), field));
    const FixedSquare square(field);
    std::vector<Taps> taps;
    Taps t;
    while (std::cin >> t[0] >> t[1] >> t[2]) {
        if (!(0 < t[0] && t[0] < t[1] && t[1] < t[2] && t[2] < degree)) return 2;
        taps.push_back(t);
    }
    if (!std::cin.eof()) return 2;
    std::vector<CoordinatePair> coordinates(taps.size());
    if (mode == "read") {
        std::ifstream file(argv[2], std::ios::binary);
        file.read(reinterpret_cast<char*>(coordinates.data()), coordinates.size()*sizeof(CoordinatePair));
        if (!file || file.peek() != std::char_traits<char>::eof()) return 2;
    }
    std::vector<std::array<Minimum, 2>> stats(taps.size());
    #pragma omp parallel for schedule(dynamic, 8)
    for (long i = 0; i < static_cast<long>(taps.size()); ++i) {
        if (mode == "write") encode(coordinates[i], taps[i]);
        auto r = decode(coordinates[i][0], basis);
        auto inverse = decode(coordinates[i][1], basis);
        GF2X test = PowerMod(r, degree, field) + 1;
        for (long e : taps[i]) test += PowerMod(r, e, field);
        if (!IsZero(test) || !IsOne(MulMod(r, inverse, field)))
            throw std::runtime_error("incorrect root or reciprocal");
        stats[i] = {analyze(r, square), analyze(inverse, square)};
    }
    if (mode == "write") {
        std::ofstream file(argv[2], std::ios::binary);
        file.write(reinterpret_cast<const char*>(coordinates.data()), coordinates.size()*sizeof(CoordinatePair));
        if (!file) return 1;
    }
    std::ofstream out(argv[3]);
    for (std::size_t i = 0; i < stats.size(); ++i) {
        for (long k = 0; k < 2; ++k) {
            const auto& m = stats[i][k];
            out << i << ' ' << k << ' ' << m.degree_value << ' ' << m.degree_shift
                << ' ' << m.weight_value << ' ' << m.weight_shift << '\n';
        }
    }
    return out ? 0 : 1;
}
