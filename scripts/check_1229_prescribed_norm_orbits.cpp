// Recompute the three circle-generator tests for both sparse roots at every index.
#include "dickson_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <array>
#include <iostream>
#include <vector>

using namespace NTL;
using dickson_1229::dickson;
using dickson_1229::from_mask;

int main() {
    ZZ mask;
    if (!(std::cin >> mask)) return 1;
    const GF2X polynomial = from_mask(mask);
    if (deg(polynomial) != 1229 || !IterIrredTest(polynomial)) return 2;
    std::array<ZZ, 4> indices;
    const ZZ circle = power2_ZZ(1229)+1;
    ZZ product(1);
    for (auto& exponent : indices) {
        ZZ prime;
        if (!(std::cin >> prime) || prime < 2 || circle % prime != 0) return 1;
        product *= prime;
        exponent = circle/prime;
    }
    if (product != circle) return 1;
    for (int candidate = 0; candidate < 2; ++candidate) {
        ZZ root_mask;
        if (!(std::cin >> root_mask)) return 1;
        const auto r = from_mask(root_mask);
        if (IsZero(r) || IsOne(r) || deg(r) >= 1229) return 2;
        const auto reciprocal = InvMod(r, polynomial);
        std::vector<int> success(513);
        #pragma omp parallel
        {
            GF2XModulus field(polynomial);
            #pragma omp for schedule(dynamic, 4)
            for (int i = 1; i <= 512; ++i) {
                const auto b = PowerXMod(ZZ(i), field);
                const auto trace = b+r+1;
                if (IsZero(trace)) continue;
                const auto t2 = SqrMod(trace,field);
                const auto first = MulMod(t2,reciprocal,field);
                if (IsZero(TraceMod(InvMod(first,polynomial),field))) continue;
                const auto binv = InvMod(b,polynomial);
                const std::array<GF2X,3> values = {first, MulMod(t2,binv,field), MulMod(first,binv,field)};
                bool full = true;
                for (const auto& exponent : indices) {
                    for (const auto& value : values) {
                        if (IsZero(dickson(exponent,value,field))) {
                            full = false;
                            break;
                        }
                    }
                    if (!full) break;
                }
                success[i] = full;
            }
        }
        for (int i = 1; i <= 512; ++i)
            if (success[i]) std::cout << i << ' ';
        std::cout << '\n';
    }
    std::cin >> std::ws;
    return !std::cin.eof();
}
