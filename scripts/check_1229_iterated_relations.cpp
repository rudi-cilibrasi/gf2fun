// Find degree-1229 roots of t^(2^k) = R(t) with a short iterate.
// Build with c++ -O3 -march=native -fopenmp check_1229_iterated_relations.cpp -lntl
// The default run checks all parents with the stated degree bound at most 32768.
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using NTL::GF2X;
using NTL::GF2XModulus;
using Map = std::pair<GF2X, GF2X>;
using Masks = std::pair<int, int>;
constexpr int n = 1229;

GF2X polynomial(int bits) {
    GF2X result;
    for (int i = 0; bits; ++i, bits >>= 1)
        if (bits & 1) SetCoeff(result, i);
    return result;
}

NTL::ZZ mask(const GF2X& f) {
    NTL::ZZ result;
    for (long i = 0; i <= deg(f); ++i)
        if (IsOne(coeff(f, i))) SetBit(result, i);
    return result;
}

Map compose(Masks outer, const Map& inner) {
    const auto [u, v] = outer;
    const auto& [a, b] = inner;
    const int d = deg(polynomial(std::max(u, v)));
    Map result;
    for (int i = 0; i <= d; ++i) {
        if (!(((u | v) >> i) & 1)) continue;
        const GF2X term = power(a, i) * power(b, d-i);
        if ((u >> i) & 1) result.first += term;
        if ((v >> i) & 1) result.second += term;
    }
    return result;
}

std::set<Masks> maps(int degree) {
    const std::array<Masks, 6> linear{{{1,2}, {1,3}, {2,1}, {2,3}, {3,1}, {3,2}}};
    std::set<Masks> reps;
    for (int u = 1; u < (2 << degree); ++u) for (int v = 1; v < (2 << degree); ++v) {
        if (std::max(u,v) < (1 << degree) || !((u|v) & 0b1010)) continue;
        if (!IsOne(GCD(polynomial(u), polynomial(v)))) continue;
        Masks canonical{u, v};
        for (const auto& l : linear) {
            // For (aT+b)/(cT+d) its inverse has masks (2d+b,2c+a).
            const auto [a, b] = l;
            Map inverse{polynomial(2*(b&1)+(a&1)), polynomial((b&2)+(a>>1))};
            auto conjugate = compose(l, compose({u, v}, inverse));
            canonical = std::min(canonical, Masks{NTL::conv<int>(mask(conjugate.first)),
                                                 NTL::conv<int>(mask(conjugate.second))});
        }
        reps.insert(canonical);
    }
    return reps;
}

struct Iterate { int k, h, s; long bound; };

std::vector<Iterate> iterates(int d, int cap) {
    std::vector<Iterate> result;
    for (int k = 1; k < n; ++k) {
        Iterate best{k, 0, 0, cap+1L};
        long degree = 1;
        for (int h = 1; degree <= cap/d; ++h) {
            degree *= d;
            int s = (k*h) % n;
            if (s > n/2) s -= n;
            if (std::abs(s) > 30) continue;
            const long q = 1L << std::abs(s);
            const long bound = s >= 0 ? degree+q : degree*q+1;
            if (bound < best.bound) best = {k, h, s, bound};
        }
        if (best.bound <= cap) result.push_back(best);
    }
    return result;
}

GF2X frobenius(GF2X arg, int exponent, const GF2XModulus& f) {
    for (int j = 0; j < exponent; ++j) SqrMod(arg, arg, f);
    return arg;
}

using Hit = std::tuple<int,int,int,NTL::ZZ>;
int main(int argc, char** argv) {
    const int cap = argc == 1 ? 32768 : std::stoi(argv[1]);
    if (argc > 2 || cap < n || cap > (1 << 20)) return 1;
    const GF2X t = polynomial(2);
    const std::array<int, 3> expected_maps{3,18,63};
    const std::array<int, 3> expected_small{92,58,48};
    const std::array<int, 3> expected_tests{294,1206,3150};
    std::vector<Hit> all_hits;
    for (int d = 2; d <= 4; ++d) {
        const auto classes = maps(d);
        if (classes.size() != static_cast<size_t>(expected_maps[d-2])) return 2;
        const std::vector<Masks> representatives(classes.begin(), classes.end());
        auto tasks = iterates(d, cap);
        int excluded = 0, max_h = 0, checked = 0;
        for (const auto& task : tasks) {
            if (task.bound < n) ++excluded;
            else max_h = std::max(max_h, task.h);
        }
        #pragma omp parallel for schedule(dynamic,1) reduction(+:checked)
        for (size_t index = 0; index < representatives.size(); ++index) {
            const auto r = representatives[index];
            std::vector<Map> powers{{t, polynomial(1)}};
            for (int h = 1; h <= max_h; ++h) powers.push_back(compose(r, powers.back()));
            for (const auto& [k, h, s, bound] : tasks) {
                if (bound < n) continue;
                auto [a, b] = powers[h];
                GF2X parent;
                if (s >= 0) parent = a + (b << (1L << s));
                else {
                    for (int j = 0; j < -s; ++j) { sqr(a,a); sqr(b,b); }
                    parent = a + (b << 1);
                }
                if (IsZero(parent)) std::abort();
                if (deg(parent) < n) continue;
                ++checked;
                GF2XModulus modulus(parent);
                GF2X factors = GCD(parent, frobenius(t, n, modulus)+t);
                factors /= GCD(factors, t*t+t);
                if (IsOne(factors)) continue;
                // Since n is prime, every remaining factor has degree n.
                for (const auto& factor : CanZass(factors)) {
                    if (deg(factor.a) != n || factor.b != 1) std::abort();
                    const GF2XModulus field(factor.a);
                    if (MulMod(frobenius(t,k,field),polynomial(r.second),field) != polynomial(r.first))
                        continue;
                    #pragma omp critical
                    all_hits.emplace_back(k, r.first, r.second, mask(factor.a));
                }
            }
        }
        std::cout << "degree " << d << ", " << classes.size() << " conjugacy classes, " << excluded
                  << " exponents excluded by degree, " << tasks.size()-excluded << " further exponents, "
                  << checked << " polynomial parents\n";
        if (cap == 32768 && (excluded != expected_small[d-2] || checked != expected_tests[d-2])) return 3;
    }
    std::sort(all_hits.begin(), all_hits.end());
    std::vector<std::tuple<int,int,int>> keys;
    for (const auto& [k,u,v,f] : all_hits) {
        keys.emplace_back(k,u,v);
        std::cout << "k=" << k << " U=" << u << " V=" << v << " modulus=" << f << '\n';
    }
    if (cap == 32768 && keys != std::vector<std::tuple<int,int,int>>{{703,6,19},{966,1,7},{986,1,7}}) return 4;
}
