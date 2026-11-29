// Enumerate the minimal polynomials of odd powers in the certified generator
// field. Compile with -O3 -std=c++17 -fopenmp -lntl -lgmp. The Python driver
// supplies the modulus and verifies the number of primitive inputs.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <omp.h>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

namespace {
constexpr int degree = 1229;
using Minimum = std::pair<long, long>; // weight, odd multiplier

struct Counts {
    long units = 0;
    Minimum all{degree + 1, 0};
    Minimum primitive{degree + 1, 0};
};

NTL::GF2X polynomial(const NTL::ZZ& mask) {
    NTL::GF2X result;
    for (long i = 0; i < NTL::NumBits(mask); ++i)
        if (NTL::bit(mask, i)) NTL::SetCoeff(result, i);
    return result;
}
}

int main() {
    using namespace NTL;
    ZZ mask;
    long shift, first, last;
    if (!(std::cin >> mask >> shift >> first >> last) || shift < 0 || shift >= degree
        || first < 1 || last < first || last > 9999999 || !(first & 1) || !(last & 1))
        return 2;

    const ZZ group = power2_ZZ(degree) - 1;
    const ZZ multiplier = shift ? power2_ZZ(shift) + 1 : to_ZZ(1);
    if (!IsOne(GCD(multiplier, group))) return 2;
    const auto modulus = polynomial(mask);
    if (deg(modulus) != degree || !IterIrredTest(modulus)) return 2;
    const GF2XModulus field(modulus);
    const auto generator = PowerXMod(multiplier, field);
    const auto increment = SqrMod(generator, field);
    const long count = (last - first)/2 + 1;
    const int threads = static_cast<int>(std::min<long>(count, omp_get_max_threads()));
    std::vector<Counts> pieces(threads);
    #pragma omp parallel num_threads(threads)
    {
        const int id = omp_get_thread_num(), workers = omp_get_num_threads();
        const long begin = count * id / workers, end = count * (id + 1) / workers;
        auto value = PowerMod(generator, first + 2*begin, field);
        auto& part = pieces[id];
        for (long i = begin; i < end; ++i) {
            const long odd = first + 2*i;
            const auto f = MinPolyMod(value, field);
            if (deg(f) != degree) NTL::LogicError("incorrect minimal polynomial degree");
            const Minimum score{weight(f), odd};
            part.all = std::min(part.all, score);
            if (std::gcd(odd, group % odd) == 1) {
                ++part.units;
                part.primitive = std::min(part.primitive, score);
            }
            MulMod(value, value, increment, field);
        }
    }
    Counts result;
    for (const auto& part : pieces) {
        result.units += part.units;
        result.all = std::min(result.all, part.all);
        result.primitive = std::min(result.primitive, part.primitive);
    }
    std::cout << count << ' ' << result.units << ' ' << result.all.first << ' '
              << result.all.second << ' ' << result.primitive.first << ' '
              << result.primitive.second << '\n';
}
