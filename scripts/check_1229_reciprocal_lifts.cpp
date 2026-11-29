// Test a batch of binary trace polynomials with the Dickson recurrence.
// Read the circle factorization, then one integer coefficient mask per line.
#include "dickson_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <string>
#include <vector>

using namespace NTL;

using dickson_1229::dickson;
using dickson_1229::from_mask;

int main(int argc, char** argv) {
    GF2X trace;
    if (argc == 1) SetX(trace);
    else if (argc == 2 && std::string(argv[1]) == "--cube") SetCoeff(trace, 3);
    else return 1;
    long count;
    if (!(std::cin >> count) || count != 4) return 1;
    ZZ order(1);
    std::vector<ZZ> primes(count);
    for (ZZ& p : primes) {
        if (!(std::cin >> p) || p <= 1) return 1;
        order *= p;
    }
    if (order != power2_ZZ(1229) + 1) return 1;
    std::vector<GF2X> inputs;
    ZZ mask;
    while (std::cin >> mask) {
        if (NumBits(mask) != 1230 || !IsOdd(mask)) return 1;
        inputs.push_back(from_mask(mask));
    }
    if (!std::cin.eof()) return 1;
    std::vector<ZZ> indices(inputs.size());
    #pragma omp parallel for schedule(dynamic)
    for (long i = 0; i < static_cast<long>(inputs.size()); ++i) {
        if (!IterIrredTest(inputs[i])) continue;
        GF2XModulus f(inputs[i]);
        if (!IsZero(dickson(order, trace, f))) continue;
        ZZ index(1);
        for (const ZZ& p : primes)
            if (IsZero(dickson(order / p, trace, f))) index *= p;
        indices[i] = index;
    }
    for (const ZZ& index : indices) std::cout << index << '\n';
}
