// Build with c++ -O3 -o check_supports check_large_prime_degree_supports.cpp -lntl -lgmp.
// Input rows are degree, three tap lanes, and optionally a small factor of 2^degree-1.
// A trinomial uses two zero lanes. Output is irreducibility and optional prime-index tests.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <stdexcept>
#include <string>

int main(int argc, char** argv) {
    try {
        const bool orders = argc == 2 && std::string(argv[1]) == "--orders";
        if (argc != 1 && !orders) throw std::runtime_error("expected only optional --orders");
        long n, a, b, c;
        while (std::cin >> n) {
            if (!(std::cin >> a >> b >> c) || c <= 0 || c >= n ||
                !((a == 0 && b == 0) || (0 < a && a < b && b < c)))
                throw std::runtime_error("invalid support");
            NTL::GF2X f;
            NTL::SetCoeff(f, n);
            NTL::SetCoeff(f, c);
            if (a) {
                NTL::SetCoeff(f, a);
                NTL::SetCoeff(f, b);
            }
            NTL::SetCoeff(f, 0);
            const bool irreducible = NTL::IterIrredTest(f);
            std::cout << irreducible;
            if (orders) {
                NTL::ZZ p;
                const NTL::ZZ group = NTL::power2_ZZ(n) - 1;
                if (!(std::cin >> p) || p <= 1 || p >= group || group % p != 0)
                    throw std::runtime_error("invalid semiprime factor");
                const NTL::GF2XModulus mod(f);
                std::cout << ' ' << !NTL::IsOne(NTL::PowerXMod(group / p, mod))
                          << ' ' << !NTL::IsOne(NTL::PowerXMod(p, mod));
            }
            std::cout << '\n';
        }
        if (!std::cin.eof()) throw std::runtime_error("invalid input row");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
