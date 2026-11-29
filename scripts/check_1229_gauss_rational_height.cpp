// Compute the minimum polynomial weight of Gauss-period rational images at
// each exact height from one through eight. Build with C++17, -O3, -fopenmp,
// -lntl and -lgmp. A polynomial mask has coefficient i in bit i.
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <utility>
#include <vector>

using namespace NTL;

unsigned polynomial_gcd(unsigned a, unsigned b) {
    while (b) {
        while (a && __builtin_clz(a) <= __builtin_clz(b))
            a ^= b << (__builtin_clz(b)-__builtin_clz(a));
        std::swap(a, b);
    }
    return a;
}

int main() {
    constexpr int n = 1229, height_limit = 8, size = 1 << (height_limit+1);
    GF2X previous(1), current;
    SetCoeff(current, 1);
    SetCoeff(current, 0);
    for (int i = 1; i < n; ++i) {
        GF2X next = (current << 1) + previous;
        previous = current;
        current = next;
    }
    if (deg(current) != n || !IterIrredTest(current)) return 1;
    GF2XModulus field(current);
    std::array<GF2X, size> coefficients, inverses;
    for (unsigned mask = 1; mask < size; ++mask) {
        for (int i = 0; (mask >> i) != 0; ++i)
            if ((mask >> i) & 1) SetCoeff(coefficients[mask], i);
        inverses[mask] = InvMod(coefficients[mask], current);
    }
    for (int height = 1; height <= height_limit; ++height) {
        int count = 0, minimum = n+1;
        std::vector<std::pair<int, int>> winners;
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:count)
        for (int a = 1 << height; a < (2 << height); ++a) {
            for (int b = 1; b < a; ++b) {
                if (polynomial_gcd(a, b) != 1) continue;
                auto r = MulMod(coefficients[a], inverses[b], field);
                auto image = MinPolyMod(r, field);
                // A/B is nonconstant of height below n, and n is prime.
                if (deg(image) != n) throw std::logic_error("incorrect field degree");
                int w = weight(image);
                ++count;
                #pragma omp critical
                {
                    if (w < minimum) {
                        minimum = w;
                        winners.clear();
                    }
                    if (w == minimum) winners.emplace_back(a, b);
                }
            }
        }
        std::sort(winners.begin(), winners.end());
        if (count != 3 * (1 << (2*height-2))) return 1;
        std::cout << height << ' ' << count << ' ' << minimum;
        for (auto [a, b] : winners) std::cout << ' ' << a << '/' << b;
        std::cout << std::endl;
    }
}
