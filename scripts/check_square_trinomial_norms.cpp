#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
// Build with C++17, NTL, GMP and OpenMP.
using namespace NTL;
namespace {
GF2X trinomial(int d, int s) {
    GF2X f(0, 1);
    SetCoeff(f, d);
    SetCoeff(f, s);
    return f;
}
ZZ key(const GF2E &v) {
    const GF2X &p = rep(v);
    std::vector<unsigned char> b(NumBytes(p));
    BytesFromGF2X(b.data(), p, b.size());
    return ZZFromBytes(b.data(), b.size());
}
GF2X norm(int d, int s, const GF2E &a, const GF2E &b) {
    GF2E ai = a, bi = b;
    std::vector<GF2EX> factors(d);
    for (auto &f : factors) {
        SetCoeff(f, 0, bi);
        SetCoeff(f, s, ai);
        SetCoeff(f, d);
        sqr(ai, ai);
        sqr(bi, bi);
    }
    while (factors.size() > 1) {
        std::vector<GF2EX> v;
        for (size_t i = 0; i < factors.size(); i += 2)
            v.push_back(i + 1 == factors.size() ? factors[i] : factors[i] * factors[i + 1]);
        factors.swap(v);
    }
    GF2X out;
    for (long i = 0; i <= deg(factors[0]); i++) {
        auto c = coeff(factors[0], i);
        if (IsOne(c))
            SetCoeff(out, i);
        else if (!IsZero(c))
            throw std::logic_error("nonbinary norm");
    }
    return out;
}
void search(int d, std::ostringstream &out, std::set<std::vector<int>> &survivors) {
    // Non-dyadic intermediate degrees. Swan excludes d divisible by eight.
    if (d % 8 == 0 || (d & (d - 1)) == 0)
        return;
    std::map<int, GF2X> polys;
    std::vector<int> middle;
    for (int s = 1; s < d; s++) {
        int v = 1 << std::min(__builtin_ctz((unsigned)d), __builtin_ctz((unsigned)s));
        GF2X f = trinomial(d / v, s / v);
        if (!IterIrredTest(f))
            continue;
        polys[s] = f;
        if (v == 1 && std::gcd(s, d) == 1)
            middle.push_back(s);
    }
    if (middle.empty())
        return;
    GF2E::init(polys.at(middle[0]));
    std::map<ZZ, GF2E> eligible;
    std::map<int, GF2E> constants;
    if (__builtin_popcount((unsigned)d) == 2)
        eligible[ZZ(1)] = to_GF2E(1);
    for (const auto &[s, p] : polys) {
        GF2E r;
        if (s == middle[0])
            r = to_GF2E(GF2X(1, 1));
        else if (constants.count(d - s))
            r = inv(constants[d - s]);
        else {
            GF2EX q;
            for (int i = 0; i <= deg(p); i++)
                if (IsOne(coeff(p, i)))
                    SetCoeff(q, i);
            r = FindRoot(q);
        }
        constants[s] = r;
        const auto first = r;
        for (int i = 0; i < deg(p); i++) {
            eligible[key(r)] = r;
            sqr(r, r);
        }
        if (r != first)
            throw std::runtime_error("incorrect orbit");
    }
    int pairs = 0, candidates = 0, irreducible = 0;
    for (int s : middle) {
        const auto b = constants.at(s);
        for (const auto &[k, a] : eligible)
            if (eligible.count(key(b / a))) {
                ++pairs;
                if (d > 3 && (a == sqr(b) || a * b == 1 || sqr(a) == b))
                    continue;
                if (a == 1 && __builtin_popcount((unsigned)s) != 1)
                    continue;
                if (a == b && __builtin_popcount((unsigned)(d - s)) != 1)
                    continue;
                GF2X f = norm(d, s, a, b);
                if (weight(f) > 5)
                    continue;
                ++candidates;
                if (!IterIrredTest(f))
                    continue;
                ++irreducible;
                std::vector<int> support;
                for (int i = 0; i <= deg(f); i++)
                    if (IsOne(coeff(f, i)))
                        support.push_back(i);
                survivors.insert(support);
                out << "F " << d << " " << s;
                for (int i = 0; i <= deg(f); i++)
                    if (IsOne(coeff(f, i)))
                        out << " " << i;
                out << "\n";
            }
    }
    out << "d " << d << " " << middle.size() << " " << eligible.size() << " " << pairs << " "
        << candidates << " " << irreducible << "\n";
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 1)
        throw std::invalid_argument("no arguments expected");
    std::vector<std::set<std::vector<int>>> survivors(256);
#pragma omp parallel for schedule(dynamic, 1)
    for (int d = 5; d <= 255; d++) {
        std::ostringstream out;
        search(d, out, survivors[d]);
#pragma omp critical
        {
            std::cout << out.str() << std::flush;
        }
    }
    const std::set<std::vector<int>> exceptional{{0, 1, 8, 17, 81}, {0, 64, 73, 80, 81}};
    for (int d = 5; d <= 255; d++) {
        if (d == 9 ? survivors[d] != exceptional : !survivors[d].empty()) {
            throw std::logic_error("unexpected square-degree survivors");
        }
    }
    const auto f = trinomial(9, 1);
    GF2X x(1, 1);
    GF2XModulus field(f);
    if (!IterIrredTest(f) || !IsOne(PowerMod(x, to_ZZ(73), field)) || IsOne(x))
        throw std::logic_error("degree-nine multiplicative index check failed");
    std::cout << "Verified the square-degree classification for 5 through 255.\n";
}
