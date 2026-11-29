// Compare Frobenius orbits after projection by the known part of 2^1229-1.
// The Python driver supplies K, the dense field and references, and sparse taps.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include "power_traces_1229.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;
using sparse_traces_1229::Taps;
using sparse_traces_1229::pentanomial;

struct Reference {
    std::uint64_t signature;
    int index;

    bool operator<(const Reference& other) const { return signature < other.signature; }
};

GF2X binary_polynomial(const ZZ& mask) {
    GF2X poly;
    for (long i = 0; i < NTL::NumBits(mask); ++i)
        if (NTL::bit(mask, i)) NTL::SetCoeff(poly, i);
    return poly;
}

// Equal Frobenius orbits have equal traces at every exponent.
std::uint64_t signature(const NTL::vec_GF2& traces, int stride) {
    std::uint64_t bits = 0;
    for (int i = 0; i < 64; ++i)
        if (NTL::IsOne(traces[(2*i+1)*stride])) bits |= std::uint64_t(1) << i;
    return bits;
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const int limit = std::stoi(argv[1]);
    ZZ known, field_mask;
    int reference_count, support_count;
    if (limit < 1 || limit > 1023 || !(std::cin >> known >> field_mask >> reference_count)
            || known <= 0 || reference_count < 1) return 1;
    std::vector<ZZ> masks(reference_count);
    for (auto& mask : masks) std::cin >> mask;
    if (!(std::cin >> support_count) || support_count < 1) return 1;
    std::vector<Taps> supports(support_count);
    for (auto& taps : supports) std::cin >> taps[0] >> taps[1] >> taps[2];
    if (!std::cin) return 1;

    const GF2X modulus = binary_polynomial(field_mask);
    std::vector<Reference> references(reference_count);
    #pragma omp parallel
    {
        const GF2XModulus field(modulus);
        const auto trace = NTL::TraceVec(modulus);
        #pragma omp for schedule(dynamic, 100)
        for (int i = 0; i < reference_count; ++i) {
            const auto projected = NTL::PowerMod(binary_polynomial(masks[i]), known, field);
            references[i] = {signature(NTL::ProjectPowers(trace, 128, projected, field), 1), i};
        }
    }
    std::sort(references.begin(), references.end());
    long long tests = 0, matches = 0;
    #pragma omp parallel for schedule(dynamic, 100) reduction(+:tests,matches)
    for (int i = 0; i < support_count; ++i) {
        const auto sparse = pentanomial(supports[i]);
        const GF2XModulus field(sparse);
        const auto trace = NTL::TraceVec(sparse);
        auto root = NTL::PowerXMod(known, field);
        for (int sign : {1, -1}) {
            if (sign == -1) root = NTL::InvMod(root, sparse);
            const auto traces = NTL::ProjectPowers(trace, 127*limit+1, root, field);
            for (int m = 1; m <= limit; m += 2) {
                ++tests;
                const auto bounds = std::equal_range(references.begin(), references.end(),
                                                       Reference{signature(traces, m), 0});
                for (auto hit = bounds.first; hit != bounds.second; ++hit) {
                    const auto minpoly = NTL::IrredPolyMod(NTL::PowerMod(root, m, field), field);
                    const GF2XModulus reference_field(modulus);
                    const auto value = NTL::PowerMod(binary_polynomial(masks[hit->index]), known,
                                                     reference_field);
                    if (!NTL::IsZero(NTL::CompMod(minpoly, value, reference_field))) continue;
                    ++matches;
                    #pragma omp critical
                    std::cout << supports[i][0] << ' ' << supports[i][1] << ' ' << supports[i][2]
                              << ' ' << sign*m << ' ' << masks[hit->index] << '\n';
                }
            }
        }
    }
    std::cerr << reference_count << " reference projections, " << tests
              << " sparse projected powers, " << matches << " exact matches\n";
}
