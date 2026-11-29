// Check each projected near match by powering the two norms and sparse root.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <map>
#include <tuple>
using namespace NTL;
namespace {
GF2X binary(const ZZ &mask) {
    GF2X f;
    for (int j = 0; j < NumBits(mask); ++j)
        if (bit(mask, j))
            SetCoeff(f, j);
    return f;
}
} // namespace
int main() {
    ZZ fm, om, rm;
    int a, b, c, count;
    if (!(std::cin >> fm >> om >> rm >> a >> b >> c >> count) || count < 0)
        return 2;
    const GF2XModulus field(binary(fm));
    const GF2X omega = binary(om), root = binary(rm);
    GF2X f(0, 1);
    for (int tap : {a, b, c, 1229})
        SetCoeff(f, tap);
    if (deg(field) != 2458 || !IsZero(CompMod(f, root, field)) || SqrMod(omega, field) + omega != 1)
        return 3;
    std::map<ZZ, GF2X> norms;
    auto norm = [&](const ZZ &key) {
        if (auto it = norms.find(key); it != norms.end())
            return it->second;
        GF2X low, high;
        for (int i = 0; 2 * i < NumBits(key); ++i) {
            if (bit(key, 2 * i))
                SetCoeff(low, i);
            if (bit(key, 2 * i + 1))
                SetCoeff(high, i);
        }
        GF2X value = low + MulMod(high, omega, field);
        GF2X z = PowerMod(value, power2_ZZ(1229) + 1, field);
        norms.emplace(key, z);
        return z;
    };
    int matches = 0;
    for (int h = 0; h < count; ++h) {
        ZZ small, large, m;
        int i, sign, j;
        if (!(std::cin >> small >> i >> sign >> large >> j >> m) || i < 0 || i >= 1229 || j < 0 ||
            j >= 1229 || (sign != 1 && sign != -1))
            return 4;
        GF2X left =
            MulMod(PowerMod(root, m, field), PowerMod(norm(small), sign * power2_ZZ(i), field), field);
        if (left == PowerMod(norm(large), power2_ZZ(j), field)) {
            std::cout << "MATCH " << small << ' ' << i << ' ' << sign << ' ' << large << ' ' << j << ' '
                      << m << '\n';
            ++matches;
        }
    }
    std::cout << "TOTAL " << count << " MATCHES " << matches << '\n';
}
