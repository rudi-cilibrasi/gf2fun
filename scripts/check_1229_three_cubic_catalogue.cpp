// Optional catalogue replay for check_1229_three_cubic_parameters.py.
// Build with C++17, -O3, -lntl -lgmp. Input coefficients have binary mask encoding.
#include "signed_quotient_1229.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>

using namespace NTL;
using projected_trace_cache_1229::binary;

struct Query {
    GF2X value;
    int target, sign, shift;
};

unsigned long bucket(const GF2X& x) {
    return IsZero(x) ? 0 : x.xrep[0];
}

int main(int argc, char** argv) {
    ZZ modulus, known;
    if (argc != 2 || !(std::cin >> modulus >> known)) return 2;
    const ZZ group = power2_ZZ(1229)-1;
    if (known <= 0 || group % known != 0) return 2;
    const ZZ cofactor = group/known;
    const GF2XModulus field(binary(modulus));
    if (deg(field) != 1229) return 2;
    std::unordered_multimap<unsigned long, Query> queries;
    for (int target = 0; target < 12; ++target) {
        ZZ mask;
        if (!(std::cin >> mask) || mask <= 0 || NumBits(mask) > 1229) return 2;
        const auto value = PowerMod(binary(mask), known, field);
        for (int sign : {1,-1}) {
            auto x = sign == 1 ? value : InvMod(value, field.val());
            const auto start = x;
            for (int j = 0; j < 1229; ++j) {
                queries.emplace(bucket(x), Query{x, target, sign, j});
                SqrMod(x, x, field);
            }
            if (x != start) throw std::runtime_error("incomplete signed Frobenius orbit");
        }
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 2;
    signed_quotient_1229::FixedBase powers(PowerXMod(known, field), NumBits(cofactor), field);
    std::ifstream catalogue(argv[1]);
    if (!catalogue) return 2;
    ZZ previous(0), mask, exponent;
    long count = 0;
    while (catalogue >> mask >> exponent) {
        if (mask <= previous || exponent < 0 || exponent >= group) return 2;
        previous = mask;
        const auto z = powers.power(exponent % cofactor, field);
        const auto matches = queries.equal_range(bucket(z));
        for (auto it = matches.first; it != matches.second; ++it) {
            const Query& match = it->second;
            if (z == match.value)
                std::cout << mask << ' ' << match.target << ' ' << match.sign << ' ' << match.shift << '\n';
        }
        ++count;
    }
    if (!catalogue.eof() || count != 178163) return 2;
    std::cout << "rows " << count << '\n';
}
