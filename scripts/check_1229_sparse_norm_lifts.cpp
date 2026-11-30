// Build with a C++17 compiler, NTL and GMP. The Python driver sends tap lists.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <string>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const std::string mode(argv[1]);
    if (mode != "irreducible" && mode != "powers") return 1;
    long count;
    while (std::cin >> count) {
        if (count < 2) return 1;
        NTL::GF2X f;
        long previous = -1;
        for (long i = 0; i < count; ++i) {
            long k;
            if (!(std::cin >> k) || k <= previous || (i == 0 && k != 0)) return 1;
            NTL::SetCoeff(f, k);
            previous = k;
        }
        if (mode == "irreducible") {
            std::cout << NTL::IterIrredTest(f) << '\n';
        } else {
            NTL::GF2XModulus modulus(f);
            long powers;
            if (!(std::cin >> powers) || powers < 1) return 1;
            for (long i = 0; i < powers; ++i) {
                NTL::ZZ exponent;
                if (!(std::cin >> exponent) || exponent <= 0) return 1;
                std::cout << NTL::IsOne(NTL::PowerXMod(exponent, modulus)) << '\n';
            }
        }
    }
    return std::cin.eof() ? 0 : 1;
}
