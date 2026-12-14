#pragma once

#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace offset1229 {
using namespace NTL;

inline GF2X read_mask() {
    std::string s;
    if (!(std::cin >> s) || s.size() < 3 || s.substr(0, 2) != "0x")
        throw std::invalid_argument("expected a hexadecimal polynomial mask on standard input");
    GF2X out;
    for (size_t i = 2; i < s.size(); ++i) {
        int digit = std::stoi(s.substr(i, 1), nullptr, 16);
        for (int b = 0; b < 4; ++b)
            if ((digit >> b) & 1) SetCoeff(out, 4 * (s.size() - i - 1) + b);
    }
    return out;
}

inline std::string mask_hex(const GF2X& p) {
    std::string s = "0x";
    for (long i = std::max(0L, deg(p)) / 4; i >= 0; --i) {
        unsigned digit = 0;
        for (int b = 0; b < 4; ++b)
            if (IsOne(coeff(p, 4*i + b))) digit |= 1u << b;
        s += "0123456789abcdef"[digit];
    }
    return s;
}

// All irreducible factors of degree dividing 20 occur once in T^(2^20) + T.
inline GF2X linear_base_part(const GF2X& p) {
    if (deg(p) <= 1) return p;
    GF2X t(1, 1), power = t;
    GF2XModulus mod(p);
    for (int i = 0; i < 20; ++i) SqrMod(power, power, mod);
    return GCD(p, power + t);
}

inline GF2X remove_linear_base(GF2X p) {
    GF2X part = linear_base_part(p);
    while (deg(part) > 0) {
        p /= part;
        part = GCD(p, part);
    }
    return p;
}

inline std::vector<GF2X> conjugates(const GF2XModulus& mod, GF2X root, long n) {
    std::vector<GF2X> orbit(n);
    for (auto& w : orbit) {
        w = root;
        SqrMod(root, root, mod);
    }
    if (root != orbit.front()) throw std::logic_error("incorrect Frobenius orbit");
    return orbit;
}

inline std::vector<GF2X> shift_powers(const GF2XModulus& mod, const GF2X& multiplier,
                               long start, long count, long n) {
    std::vector<GF2X> powers((start+count-1)/n - start/n + 1);
    PowerMod(powers.front(), multiplier, start/n, mod);
    for (size_t i = 1; i < powers.size(); ++i) MulMod(powers[i], powers[i-1], multiplier, mod);
    return powers;
}

}  // namespace offset1229
