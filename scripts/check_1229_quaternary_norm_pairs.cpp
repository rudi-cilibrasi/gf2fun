// Verify the projected logarithms and find all known-prime failures among
// Frobenius-twisted products and quotients of the 42 quaternary factor norms.
#include "projected_trace_cache_1229.hpp"
#include <iostream>
#include <vector>

int main() {
    using namespace NTL;
    using projected_trace_cache_1229::binary;
    constexpr int n = 1229, count = 42;
    ZZ modulus_mask, omega_mask, known, cofactor;
    if (!(std::cin >> modulus_mask >> omega_mask >> known >> cofactor)) return 1;
    const ZZ group_order = power2_ZZ(n)-1, norm_exponent = power2_ZZ(n)+1;
    const GF2X modulus = binary(modulus_mask), omega = binary(omega_mask);
    if (deg(modulus) != 2*n || !IterIrredTest(modulus) || known*cofactor != group_order) return 2;
    const GF2XModulus field(modulus);
    if (!IsOne(SqrMod(omega,field)+omega)) return 2;
    const GF2X base = PowerXMod(norm_exponent*known,field);
    std::vector<GF2X> norms;
    for (int i = 0; i < count; ++i) {
        unsigned mask;
        ZZ logarithm;
        if (!(std::cin >> mask >> logarithm) || logarithm < 0 || logarithm >= cofactor) return 1;
        GF2X low, high;
        for (int j = 0; mask; ++j, mask >>= 2) {
            if (mask & 1) SetCoeff(low,j);
            if (mask & 2) SetCoeff(high,j);
        }
        GF2X value = PowerMod(low+MulMod(high,omega,field),norm_exponent,field);
        if (PowerMod(value,known,field) != PowerMod(base,logarithm,field)) return 3;
        norms.push_back(value);
    }
    ZZ prime_product(1);
    for (int k = 0; k < 4; ++k) {
        ZZ prime;
        if (!(std::cin >> prime) || prime < 2 || group_order % prime != 0) return 1;
        prime_product *= prime;
        std::vector<GF2X> positive, negative;
        for (const auto& value : norms) {
            auto projected = PowerMod(value,group_order/prime,field);
            if (IsOne(projected)) return 4;
            positive.push_back(projected);
            negative.push_back(InvMod(projected,modulus));
        }
        for (int i = 0; i < count; ++i) {
            auto projected = positive[i];
            for (int j = 0; j < n; ++j) {
                for (int b = i+1; b < count; ++b) {
                    if (projected == positive[b]) std::cout << i << ' ' << b << ' ' << j << ' ' << k << " -1\n";
                    if (projected == negative[b]) std::cout << i << ' ' << b << ' ' << j << ' ' << k << " 1\n";
                }
                SqrMod(projected,projected,field);
            }
            if (projected != positive[i]) return 5;
        }
    }
    if (prime_product != known) return 6;
}
