// Recover all binary S-unit decompositions of the archived degree-1229 supports.
#include <NTL/GF2X.h>
#include <algorithm>
#include <cstdint>

#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Poly = NTL::GF2X;
using Mod = NTL::GF2XModulus;
using Mask = uint32_t;
constexpr int n = 1229;
using Taps = std::vector<int>;
Poly poly(unsigned mask) {
    Poly p;
    for (int j = 0; mask; mask >>= 1, ++j)
        if (mask & 1)
            NTL::SetCoeff(p, j);
    return p;
}
std::vector<Poly> base(int limit) {
    std::vector<Poly> ps;
    for (unsigned m = 2; m < (1u << (limit + 1)); ++m) {
        Poly p = poly(m);
        if (std::none_of(ps.begin(), ps.end(), [&](const Poly &q) {
                return 2 * NTL::deg(q) <= NTL::deg(p) && NTL::divide(p, q);
            }))
            ps.push_back(p);
    }
    return ps;
}
Poly section(const Poly &p) {
    Poly result;
    for (long j = 1; j <= NTL::deg(p); j += 2)
        if (NTL::IsOne(NTL::coeff(p, j)))
            NTL::SetCoeff(result, j / 2);
    return result;
}
// For a prime p, the columns of this binary matrix are the residues of
// R p_i'/p_i modulo p^e. Keep the least precision giving full column rank.
struct Probe {
    std::vector<Poly> piv;
    std::vector<Mask> masks;
    Mod modulus;
    std::vector<Poly> term, derivative; // X^i and R (X^i)' at this precision
    long exponent;
    Probe(const Poly &p, const std::vector<Poly> &columns, const Poly &radical) {
        Poly modulus_poly(1);
        for (exponent = 1;; ++exponent) {
            modulus_poly *= p;
            const long dim = NTL::deg(modulus_poly);
            piv.assign(dim, Poly());
            masks.assign(dim, 0);
            size_t rank = 0;
            for (size_t j = 0; j < columns.size(); ++j) {
                Poly c = columns[j] % modulus_poly;
                Mask m = Mask(1) << j;
                while (!NTL::IsZero(c)) {
                    long i = NTL::deg(c);
                    if (!masks[i]) {
                        piv[i] = c;
                        masks[i] = m;
                        ++rank;
                        break;
                    }
                    c += piv[i];
                    m ^= masks[i];
                }
            }
            if (rank == columns.size())
                break;
            if (exponent > NTL::deg(radical) + 1)
                throw std::runtime_error("missing local injection");
        }
        NTL::build(modulus, modulus_poly);
        term.resize(n + 1);
        derivative.resize(n + 1);
        term[0] = 1;
        for (int i = 1; i <= n; ++i) {
            NTL::MulByXMod(term[i], term[i - 1], modulus);
            if (i == 1)
                derivative[i] = radical % modulus_poly;
            else if (i % 2) {
                NTL::MulByXMod(derivative[i], derivative[i - 2], modulus);
                NTL::MulByXMod(derivative[i], derivative[i], modulus);
            }
        }
    }
    bool recover(const Taps &taps, Mask &mask) const {
        Poly f, df;
        for (int i : taps) {
            f += term[i];
            df += derivative[i];
        }
        // The input is a degree-n irreducible coprime to the probing prime.
        Poly target = NTL::MulMod(NTL::InvMod(f, modulus.val()), df, modulus);
        mask = 0;
        while (!NTL::IsZero(target)) {
            long i = NTL::deg(target);
            if (!masks[i])
                return false;
            mask ^= masks[i];
            target += piv[i];
        }
        return true;
    }
};
Poly rough(Poly h, Mask excluded, const std::vector<std::vector<Poly>> &powers) {
    // At a prime dividing squarefree U the derivative of Uf is a unit.
    // Remove all remaining small prime powers, retaining exact multiplicities.
    if (NTL::IsZero(h))
        throw std::runtime_error("zero coefficient section");
    for (size_t i = 0; i < powers.size() && NTL::deg(h) > 0; ++i) {
        if ((excluded >> i) & 1)
            continue;
        if (i == 0) {
            long v = 0;
            while (NTL::IsZero(NTL::coeff(h, v)))
                ++v;
            NTL::RightShift(h, h, v);
            continue;
        }
        const auto &pp = powers[i];
        Poly q;
        if (!NTL::divide(q, h, pp.front()))
            continue;
        h = q;
        for (auto it = pp.rbegin(); it != pp.rend(); ++it)
            if (NTL::deg(*it) <= NTL::deg(h) && NTL::divide(q, h, *it))
                h = q;
    }
    return h;
}
struct Products {
    int lowbits;
    Mask lowmask;
    std::vector<Poly> left, right;
    static std::vector<Poly> build(const std::vector<Poly> &ps, int from, int to) {
        std::vector<Poly> table(1u << (to - from));
        table[0] = 1;
        for (int i = from; i < to; ++i) {
            unsigned step = 1u << (i - from);
            for (unsigned j = 0; j < step; ++j)
                table[step + j] = table[j] * ps[i];
        }
        return table;
    }
    explicit Products(const std::vector<Poly> &ps)
        : lowbits(ps.size() / 2), lowmask((1u << lowbits) - 1), left(build(ps, 0, lowbits)),
          right(build(ps, lowbits, ps.size())) {}
    Poly get(Mask m) const { return left[m & lowmask] * right[m >> lowbits]; }
};
int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "Usage: check_1229_smooth_unit_equations DEGREE_LIMIT|branches < supports\n";
        return 1;
    }
    const bool branches = std::string(argv[1]) == "branches";
    int limit = branches ? 5 : std::stoi(argv[1]);
    if (limit < 2 || limit > 6)
        return 1;
    auto ps = base(limit);
    if (branches) {
        // Add the nonlinear factors of the two sparse candidates' lower terms
        // and their reciprocals. These masks follow the degree-five base in order.
        for (unsigned mask : {0x49u, 0x61ffu, 0x7fc3u, 0x40201u, 0x108421u})
            ps.push_back(poly(mask));
    }
    Poly radical(1);
    for (const auto &p : ps)
        radical *= p;
    long d = NTL::deg(radical);
    std::vector<Poly> cols;
    std::vector<std::vector<Poly>> powers;
    std::vector<Mask> reciprocals;
    for (size_t j = 0; j < ps.size(); ++j) {
        const auto &p = ps[j];
        cols.push_back((radical / p) * NTL::diff(p));
        std::vector<Poly> pp{p};
        while (2 * NTL::deg(pp.back()) <= n + d)
            pp.push_back(NTL::sqr(pp.back()));
        powers.push_back(std::move(pp));
        Mask m = NTL::deg(p) % 2;
        if (j) {
            auto reciprocal = std::find(ps.begin(), ps.end(), NTL::reverse(p));
            if (reciprocal == ps.end())
                throw std::runtime_error("base lacks a reciprocal");
            m ^= 1u << std::distance(ps.begin(), reciprocal);
        }
        reciprocals.push_back(m);
    }
    std::vector<Probe> probes;
    long maximum = 0;
    for (const auto &p : ps) {
        probes.emplace_back(p, cols, radical);
        maximum += NTL::deg(p) * std::max(0L, probes.back().exponent - 2);
    }
    maximum += std::max(0L, probes.front().exponent - 2);
    if (maximum >= n - d - 1)
        throw std::runtime_error("local agreement bound is insufficient");
    std::cout << "base " << ps.size() << " degree " << d << " zero budget " << maximum
              << " required " << n - d - 1 << " powers";
    for (auto &p : probes)
        std::cout << ' ' << p.exponent;
    std::cout << '\n';
    // Split the parity mask in half so all products need only O(2^(m/2)) storage.
    Products products(ps);
    std::vector<Taps> rows;
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream input(line);
        Taps taps{0};
        int e;
        while (input >> e) {
            if (e <= taps.back() || e >= n)
                throw std::runtime_error("invalid interior exponent");
            taps.push_back(e);
        }
        if (!input.eof())
            throw std::runtime_error("invalid support");
        taps.push_back(n);
        rows.push_back(std::move(taps));
    }
    std::vector<std::vector<std::pair<Mask, Mask>>> answers(rows.size());
    long local = 0, small = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+ : local, small)
    for (size_t j = 0; j < rows.size(); ++j) {
        const auto &r = rows[j];
        std::vector<Mask> choices;
        Mask m;
        for (const auto &probe : probes)
            if (probe.recover(r, m))
                choices.push_back(m);
        // Under X=1/Y the parity at zero becomes n+deg(U) modulo two.
        Taps rev;
        for (auto i = r.rbegin(); i != r.rend(); ++i)
            rev.push_back(n - *i);
        if (probes.front().recover(rev, m)) {
            Mask original = n % 2;
            for (size_t i = 0; i < ps.size(); ++i)
                if ((m >> i) & 1)
                    original ^= reciprocals[i];
            choices.push_back(original);
        }
        std::sort(choices.begin(), choices.end());
        choices.erase(std::unique(choices.begin(), choices.end()), choices.end());
        local += choices.size();
        if (choices.size() < 2)
            continue;
        std::vector<std::pair<Mask, Poly>> admissible;
        Poly f;
        for (int e : r)
            NTL::SetCoeff(f, e);
        for (Mask u : choices) {
            Poly h = rough(section(products.get(u) * f), u, powers);
            if (NTL::deg(h) <= (d - 1) / 2)
                admissible.emplace_back(u, std::move(h));
        }
        small += admissible.size();
        for (size_t i = 0; i < admissible.size(); ++i)
            for (size_t k = 0; k < i; ++k) {
                const auto &a = admissible[k];
                const auto &b = admissible[i];
                // The square factor gcd(U,V)^2 only contributes primes of S.
                if (a.second == b.second &&
                    a.second ==
                        rough(section(products.get(a.first ^ b.first)), a.first ^ b.first, powers))
                    answers[j].emplace_back(a.first, b.first);
            }
    }
    for (size_t i = 0; i < answers.size(); ++i)
        for (auto r : answers[i])
            std::cout << i << ' ' << r.first << ' ' << r.second << '\n';
    std::cout << "candidates " << local << " small " << small << '\n';
}
