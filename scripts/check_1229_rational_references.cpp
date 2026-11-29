// Emit each reference element's binary minimal polynomial, in catalogue order.
// The Python driver supplies the certified field modulus and the sorted masks.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <vector>

namespace {
NTL::GF2X unpack(const NTL::ZZ &value) {
    NTL::GF2X f;
    for (long i = 0; i < NTL::NumBits(value); ++i)
        if (NTL::bit(value, i)) NTL::SetCoeff(f, i);
    return f;
}
} // namespace

int main() {
    NTL::ZZ modulus;
    size_t count;
    if (!(std::cin >> modulus >> count) || count != 1304685) return 1;
    std::vector<NTL::GF2X> elements(count);
    for (auto &x : elements) {
        NTL::ZZ mask;
        if (!(std::cin >> mask)) return 1;
        x = unpack(mask);
    }
    const NTL::GF2XModulus field(unpack(modulus));
    std::vector<std::array<unsigned char, 154>> rows(count);
    int invalid = 0;
#pragma omp parallel for schedule(static) reduction(+ : invalid)
    for (size_t i = 0; i < count; ++i) {
        const auto f = NTL::IrredPolyMod(elements[i], field);
        if (NTL::deg(f) != 1229) ++invalid;
        NTL::BytesFromGF2X(rows[i].data(), f, 154);
    }
    if (invalid) return 2;
    std::cout.write(reinterpret_cast<const char *>(rows.data()), rows.size() * 154);
    return std::cout ? 0 : 3;
}
