// Minimal-polynomial weights of the Frobenius-orbit family in degree 1229.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <array>
#include <algorithm>
#include <iostream>
#include <string_view>
#include <vector>

using namespace NTL;

GF2X unpack(const ZZ& mask) {
    GF2X p;
    for (long i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(p, i);
    return p;
}

int main(int argc, char** argv) {
    const bool known_centers = argc == 2 && std::string_view(argv[1]) == "--known-centers";
    if (argc != 1 && !known_centers) return 1;
    constexpr int degree = 1229;
    ZZ field_mask, known, cofactor;
    int count, controls;
    if (!(std::cin >> field_mask >> known >> cofactor >> count) || count != 336)
        return 1;
    const GF2XModulus field(unpack(field_mask));
    std::vector<ZZ> offsets(count);
    for (auto& offset : offsets) std::cin >> offset;
    if (!(std::cin >> controls) || controls != 19) return 1;
    for (int i = 0; i < controls; ++i) {
        ZZ root, expected;
        if (!(std::cin >> root >> expected) || IrredPolyMod(unpack(root), field) != unpack(expected))
            return 2;
    }
    const ZZ group_order = known*cofactor;
    const ZZ projection = known*InvMod(known % cofactor, cofactor);
    std::vector<GF2X> scales;
    if (known_centers) {
        for (int k = 0; k < 8; ++k)
            scales.push_back(PowerXMod((cofactor-k*projection) % group_order, field));
    } else {
        const GF2X denominator = PowerMod(unpack(ZZ(0x15f)), projection, field);
        scales.push_back(MulMod(PowerXMod(cofactor, field), InvMod(denominator, field.val()), field));
    }
    std::array<long, degree+2> histogram{};
    std::array<int,4> best{degree+2, count, degree, 8};
    long invalid = 0;
    #pragma omp parallel
    {
        std::array<long, degree+2> local{};
        std::array<int,4> low{degree+2, count, degree, 8};
        #pragma omp for schedule(dynamic) reduction(+:invalid)
        for (int i = 0; i < count; ++i) {
            if (known_centers && IsZero(offsets[i])) continue;
            GF2X orbit = PowerXMod((projection*offsets[i]) % group_order, field);
            const int shifts = IsZero(offsets[i]) ? 1 : degree;
            for (int t = 0; t < shifts; ++t) {
                for (int k = 0; k < int(scales.size()); ++k) {
                    const GF2X value = MulMod(scales[k], orbit, field);
                    const GF2X f = IrredPolyMod(value, field);
                    if (deg(f) != degree) ++invalid;
                    const int w = weight(f);
                    ++local[w];
                    low = std::min(low, std::array<int,4>{w,i,t,k});
                }
                SqrMod(orbit, orbit, field);
            }
        }
        #pragma omp critical
        {
            for (int j = 0; j <= degree+1; ++j) histogram[j] += local[j];
            best = std::min(best, low);
        }
    }
    long count_all = 0;
    for (int w = 0; w <= degree+1; ++w) {
        if (histogram[w]) std::cout << w << " " << histogram[w] << "\n";
        count_all += histogram[w];
    }
    if (count_all != (known_centers ? 3293720 : 411716) || invalid || best[1] == count) return 3;
    std::cerr << count_all << " degree-" << degree << " polynomials, " << controls
              << " exact sparse controls, minimum " << best[0] << " at offset "
              << offsets[best[1]] << " shift " << best[2] << " center " << best[3] << "\n";
}
