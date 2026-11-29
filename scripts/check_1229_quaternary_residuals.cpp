// Verify all used norm logarithms and all four prime-index tests after deletion.
// Build with g++ -O3 -std=c++17 -fopenmp SOURCE -lntl -lgmp -o BACKEND.
#include "projected_trace_cache_1229.hpp"
#include <array>
#include <iostream>
#include <vector>

using namespace NTL;
using projected_trace_cache_1229::binary;
constexpr int n = 1229;
using Projections = std::array<GF2X, 4>;

struct Factor {
    ZZ mask, logarithm;
    Projections projection;
};

int main() {
    ZZ modulus_mask, omega_mask, known, cofactor;
    if (!(std::cin >> modulus_mask >> omega_mask >> known >> cofactor)) return 1;
    const GF2X modulus = binary(modulus_mask), omega = binary(omega_mask);
    const ZZ group = power2_ZZ(n)-1, norm = power2_ZZ(n)+1;
    std::array<ZZ, 4> primes;
    ZZ product(1);
    for (auto& p : primes) {
        if (!(std::cin >> p) || p <= 1 || known % p != 0) return 1;
        product *= p;
    }
    if (known != product || group != known*cofactor || deg(modulus) != 2*n || !IterIrredTest(modulus)) return 2;
    const GF2XModulus field(modulus);
    if (!IsOne(SqrMod(omega,field)+omega)) return 2;
    std::array<GF2X, 2> roots;
    int count;
    if (!(std::cin >> count) || count < 0) return 1;
    for (auto& root : roots) {
        ZZ mask;
        if (!(std::cin >> mask)) return 1;
        root = binary(mask);
        if (!IsOne(PowerMod(root,group,field))) return 2;
    }
    std::vector<Factor> factors(count);
    for (auto& factor : factors)
        if (!(std::cin >> factor.mask >> factor.logarithm) ||
            factor.mask <= 0 || factor.logarithm < 0 || factor.logarithm >= cofactor) return 1;
    const GF2X base = PowerXMod(norm*known,field);
    int errors = 0;
    #pragma omp parallel reduction(+:errors)
    {
        const GF2XModulus local_field(modulus);
        #pragma omp for schedule(dynamic)
        for (int i = 0; i < count; ++i) {
            auto& factor = factors[i];
            GF2X low, high;
            for (int j = 0; 2*j < NumBits(factor.mask); ++j) {
                if (bit(factor.mask,2*j)) SetCoeff(low,j);
                if (bit(factor.mask,2*j+1)) SetCoeff(high,j);
            }
            const GF2X value = PowerMod(low+MulMod(omega,high,local_field),norm,local_field);
            if (PowerMod(value,known,local_field) != PowerMod(base,factor.logarithm,local_field)) ++errors;
            const GF2X projected = PowerMod(value,cofactor,local_field);
            for (int k = 0; k < 4; ++k)
                factor.projection[k] = PowerMod(projected,known/primes[k],local_field);
        }
    }
    if (errors) return 3;
    for (int t = 0; t < 2; ++t) {
        Projections current;
        for (int k = 0; k < 4; ++k) {
            current[k] = PowerMod(roots[t],group/primes[k],field);
            if (IsOne(current[k])) return 4;
        }
        const Projections first = current;
        for (int j = 0; j < n; ++j) {
            int row_t, row_j, size;
            if (!(std::cin >> row_t >> row_j >> size) || row_t != t || row_j != j || size < 0) return 1;
            Projections identity;
            for (auto& v : identity) set(v);
            std::vector<Projections> choices{identity};
            for (int l = 0; l < size; ++l) {
                int i, m;
                if (!(std::cin >> i >> m) || i < 0 || i >= count || m < 1) return 1;
                std::vector<Projections> next;
                for (auto previous : choices) {
                    next.push_back(previous);
                    for (int power = 1; power <= m; ++power) {
                        for (int k = 0; k < 4; ++k)
                            MulMod(previous[k],previous[k],factors[i].projection[k],field);
                        next.push_back(previous);
                    }
                }
                choices.swap(next);
            }
            for (int k = 0; k < 4; ++k) {
                SqrMod(current[k],current[k],field);  // projection of r^(2^(j+1))
                for (size_t index = 0; index < choices.size(); ++index)
                    if (current[k] == choices[index][k])
                        std::cout << t << ' ' << j << ' ' << index << ' ' << k << '\n';
            }
        }
        if (current != first) return 6;
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 1;
}
