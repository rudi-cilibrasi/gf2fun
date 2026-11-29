// Original-field check in model (6,246), including a second computation in H.
// Build with c++ -O3 -std=c++17 check_1229_height_two_anchor_order.cpp -lntl.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

static GF2X read_mask() {
    ZZ mask;
    if (!(std::cin >> mask) || mask < 0) throw std::runtime_error("invalid mask");
    std::vector<unsigned char> bytes(std::max(1L, NumBytes(mask)));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

static ZZ as_integer(const GF2X& value) {
    std::vector<unsigned char> bytes(std::max(1L, NumBytes(value)));
    BytesFromGF2X(bytes.data(), value, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

int main() {
    try {
        const GF2XModulus E(read_mask()), H(read_mask());
        const GF2X theta = read_mask(), g = read_mask();
        const GF2X x(1, 1);
        if (deg(E) != 12290 || deg(H) != 1229 || !IsZero(CompMod(H.val(), g, E)))
            throw std::runtime_error("incorrect field embedding");
        std::array<GF2X, 2> masks{read_mask(), read_mask()};
        GF2X quartic;
        std::array<GF2X, 5> coefficients;
        for (GF2X& c : coefficients) c = CompMod(read_mask(), theta, E);
        if (!IsOne(coefficients.back())) throw std::runtime_error("not monic");
        for (auto i = coefficients.rbegin(); i != coefficients.rend(); ++i)
            quartic = MulMod(quartic, x, E) + *i;
        const ZZ group = power2_ZZ(1229) - 1;
        const ZZ norm_power = (power2_ZZ(12290) - 1) / group;
        const std::array<GF2X, 2> norms{
            PowerMod(x, 2 * norm_power, E), PowerMod(quartic, norm_power, E)};
        // The two poles are the roots of h(X)=X^2+X+v over the constant field.
        GF2X v_bits;
        for (long j = 0; j < 8; ++j) if ((246 >> j) & 1) SetCoeff(v_bits, j);
        const GF2X v = CompMod(v_bits, theta, E);
        const GF2X h = SqrMod(x, E) + x + v;
        const GF2X pole_norm = PowerMod(h, norm_power, E);
        if (!IsOne(MulMod(norms[0], PowerMod(pole_norm, 2048, E), E)))
            throw std::runtime_error("failed pole-norm power identity");
        std::array<ZZ, 4> primes;
        for (ZZ& prime : primes)
            if (!(std::cin >> prime) || prime <= 1 || group % prime != 0)
                throw std::runtime_error("invalid group factor");
        // Evaluate the relative quotient in the original binary presentation.
        const GF2X quotient_bits = read_mask(), root = read_mask(), common_root = read_mask();
        if (CompMod(common_root, g, E) != root)
            throw std::runtime_error("incorrect Seroussi root orientation");
        std::array<GF2X, 1024> constants;
        GF2X basis_value(1);
        for (int j = 0; j < 10; ++j) {
            for (int k = 0; k < (1 << j); ++k)
                constants[k + (1 << j)] = constants[k] + basis_value;
            basis_value = MulMod(basis_value, theta, E);
        }
        GF2X quotient;
        for (long j = deg(quotient_bits) / 10; j >= 0; --j) {
            int index = 0;
            for (int i = 0; i < 10; ++i)
                if (IsOne(coeff(quotient_bits, 10 * j + i))) index |= 1 << i;
            quotient = MulMod(quotient, x, E) + constants[index];
        }
        const GF2X conjugate = PowerMod(root, power2_ZZ(643), E);
        if (MulMod(quotient, quartic, E) != conjugate ||
            MulMod(PowerMod(quotient, norm_power, E), norms[1], E) != PowerMod(conjugate, 10, E))
            throw std::runtime_error("incorrect Seroussi complementary norm");
        for (size_t i = 0; i < norms.size(); ++i) {
            if (CompMod(masks[i], g, E) != norms[i] || !IsOne(PowerMod(norms[i], group, E)))
                throw std::runtime_error("incorrect norm or coordinate");
            const GF2X minimal = MinPolyMod(masks[i], H);
            if (deg(minimal) != 1229 || !IsZero(CompMod(minimal, norms[i], E)))
                throw std::runtime_error("incorrect minimal polynomial");
            std::cout << "minimal " << as_integer(minimal) << '\n';
            for (const ZZ& p : primes) {
                const GF2X value = PowerMod(norms[i], group / p, E);
                const GF2X small = PowerMod(masks[i], group / p, H);
                if (IsOne(value) || CompMod(small, g, E) != value)
                    throw std::runtime_error("failed prime-index comparison");
                std::cout << "power " << as_integer(small) << '\n';
            }
        }
        ZZ exponent, cofactor;
        if (std::cin >> exponent >> cofactor) {
            if (cofactor <= 1 || group % cofactor != 0 || exponent < 0 || exponent >= cofactor)
                throw std::runtime_error("invalid cofactor projection");
            if (PowerMod(norms[0], (group / cofactor) * exponent, E) !=
                PowerMod(norms[1], group / cofactor, E))
                throw std::runtime_error("failed quartic cofactor logarithm");
            std::cout << "cofactor verified\n";
        }
    } catch (const std::exception& exc) {
        std::cerr << exc.what() << '\n';
        return 1;
    }
}
