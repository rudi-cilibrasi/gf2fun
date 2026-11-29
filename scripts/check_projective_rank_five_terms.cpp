// Build with g++ -O3 -std=c++17 SOURCE -lntl -lgmp -o check-rank-five.
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <set>
#include <stdexcept>

using namespace NTL;

int main() {
    constexpr long limit = 160000;
    std::set<long> trinomials, pentanomials;
    for (long k : {1, 2, 4}) {
        for (long u = 1; u <= k; ++u) {
            if (k % u) continue;
            const long s = 1L << u;
            for (long d = 1 + s + s * s; k * d <= limit; d = 1 + s * d) {
                GF2X f;
                SetCoeff(f, 0);
                SetCoeff(f, 1);
                SetCoeff(f, d);
                if (k > 1) {
                    SetCoeff(f, k);
                    SetCoeff(f, k * d);
                }
                if (!IterIrredTest(f)) continue;
                (k == 1 ? trinomials : pentanomials).insert(k * d);
                if (k * d == 1364) {
                    if (!IsOne(PowerXMod((power2_ZZ(1364) - 1) / 397, GF2XModulus(f))))
                        throw std::runtime_error("degree-1364 index test failed");
                }
            }
        }
    }
    if (trinomials != std::set<long>{7, 15, 63, 127, 32767}
            || pentanomials != std::set<long>{14, 254, 682, 1364, 65534})
        throw std::runtime_error("unexpected irreducible degrees");
    std::cout << "Verified the separated five-term census through degree " << limit << ".\n";
}
