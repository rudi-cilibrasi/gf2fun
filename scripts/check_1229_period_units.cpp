// Check cyclotomic trace values in one binary field and return their minimal polynomials.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

using namespace NTL;

GF2X from_mask(const ZZ& mask) {
    GF2X polynomial;
    for (long i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(polynomial, i);
    return polynomial;
}

ZZ to_mask(const GF2X& polynomial) {
    ZZ mask;
    for (long i = 0; i <= deg(polynomial); ++i)
        if (IsOne(coeff(polynomial, i))) SetBit(mask, i);
    return mask;
}

struct Input {
    long conductor;
    ZZ exponent;
    ZZ polynomial;
};

// Negative shift indices give reciprocals up to Frobenius, preserving weight.
void check_pairs(const GF2XModulus& field) {
    constexpr long half = 1229 / 2;
    const ZZ group = power2_ZZ(1229) - 1;
    for (bool quotient : {false, true}) {
        long count = 0, minimum = 1229;
        #pragma omp parallel for schedule(dynamic) reduction(+:count) reduction(min:minimum)
        for (long j = 1; j <= half; ++j) {
            ZZ exponent = power2_ZZ(j) - 1;
            if (quotient) exponent = InvMod(exponent, group);
            GF2X base = PowerXMod(exponent, field);
            GF2X inverse = InvMod(base, field.val());
            GF2X conjugate = base;
            const long last = quotient ? half : j;
            for (long k = 1; k <= last; ++k) {
                SqrMod(conjugate, conjugate, field);
                GF2X point = MulMod(conjugate, inverse, field);
                GF2X minimal = IrredPolyMod(point, field);
                if (deg(minimal) != 1229) throw std::logic_error("bad field degree");
                minimum = std::min(minimum, weight(minimal));
                ++count;
            }
        }
        std::cout << count << " " << minimum << '\n';
    }
}

int main(int argc, char** argv) {
    ZZ modulus_mask;
    if (!(std::cin >> modulus_mask)) return 1;
    GF2X modulus = from_mask(modulus_mask);
    if (deg(modulus) != 1229 || !IterIrredTest(modulus)) return 1;
    GF2XModulus field(modulus);
    if (argc == 2 && std::string(argv[1]) == "--pairs") {
        check_pairs(field);
        return 0;
    }
    if (argc != 1) return 1;
    std::vector<Input> inputs;
    Input row;
    while (std::cin >> row.conductor >> row.exponent >> row.polynomial)
        inputs.push_back(row);
    if (!std::cin.eof()) return 1;
    std::vector<ZZ> outputs(inputs.size());
    #pragma omp parallel for schedule(dynamic)
    for (long i = 0; i < static_cast<long>(inputs.size()); ++i) {
        const Input& input = inputs[i];
        GF2X value = from_mask(input.polynomial);
        if (deg(value) <= 0 || deg(value) >= 1229 ||
            value != PowerXMod(input.exponent, field)) continue;
        outputs[i] = to_mask(IrredPolyMod(value, field));
    }
    for (const ZZ& output : outputs) std::cout << output << '\n';
}
