// Compile with c++ -O3 -std=c++17 check_1229_height_two_signed_weights.cpp -lntl.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

static GF2X read_element() {
    ZZ mask;
    if (!(std::cin >> mask) || mask < 0) throw std::runtime_error("invalid binary mask");
    std::vector<unsigned char> bytes(std::max(1L, NumBytes(mask)));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

static ZZ minimal_mask(const GF2X& member, const GF2XModulus& h) {
    const GF2X f = MinPolyMod(member, h);
    if (IsOne(member) || IsZero(member) || deg(f) != 1229 ||
        !IsOne(ConstTerm(f)) || !IsZero(CompMod(f, member, h)) ||
        coeff(f, 1228) != TraceMod(member, h))
        throw std::runtime_error("invalid minimal polynomial");
    std::vector<unsigned char> bytes(NumBytes(f));
    BytesFromGF2X(bytes.data(), f, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

int main(int argc, char** argv) {
    try {
        const GF2XModulus h(read_element());
        if (deg(h) != 1229 || !IterIrredTest(h.val())) throw std::runtime_error("invalid field");
        const GF2X r = read_element(), w = read_element();
        if (argc == 2 && std::string(argv[1]) == "--pullbacks") {
            GF2X member = r, step = PowerMod(InvMod(w, h), 64, h);
            for (int i = 0; i < 436; ++i) {
                std::cout << i << ' ' << minimal_mask(member, h) << '\n';
                member = MulMod(member, step, h);
                for (int j = 0; j < 11; ++j) SqrMod(step, step, h);
            }
            return 0;
        }
        if (argc != 1) throw std::runtime_error("unexpected argument");
        const GF2X v = read_element();
        const GF2X y = MulMod(PowerMod(r, 10 * power2_ZZ(643), h), InvMod(v, h), h);
        const std::array<GF2X, 4> factors{w, v, y, w};
        for (size_t i = 0; i < factors.size(); ++i) {
            const GF2X& source = i == 3 ? v : r;
            for (int sign : {1, -1}) {
                const GF2X first = sign == 1 ? source : InvMod(source, h);
                GF2X conjugate = first;
                for (long j = 0; j < 1229; ++j) {
                    const GF2X member = MulMod(factors[i], conjugate, h);
                    std::cout << i << ' ' << sign << ' ' << j << ' '
                              << minimal_mask(member, h) << '\n';
                    SqrMod(conjugate, conjugate, h);
                }
                if (conjugate != first) throw std::runtime_error("incomplete orbit");
            }
        }
    } catch (const std::exception& exc) {
        std::cerr << exc.what() << '\n';
        return 1;
    }
}
