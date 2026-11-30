// Factor signed pencils over F_1024. Input rows are decimal integers
//   weight, packed numerator a, packed denominator b, packed compact quotient.
// Ten bits encode each coefficient, constant first. The output gives each
// monic prime's packed mask and net exponent, including the compact weight -q.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using Element = std::uint16_t;
using Mask = std::uint64_t;
using Exponent = std::int64_t;
constexpr unsigned q = 1024;

Element multiply[q][q], inverse[q], squares[q], square_roots[q], as_roots[q];
std::unordered_map<Mask, Exponent> exponents;

void initialize_field() {
    for (unsigned a = 0; a < q; ++a) {
        for (unsigned b = 0; b < q; ++b) {
            unsigned x = a, y = b, value = 0;
            while (y) {
                if (y & 1) value ^= x;
                y >>= 1;
                x = (x << 1) ^ ((x & 512) ? 0x409 : 0);
            }
            multiply[a][b] = value;
            if (value == 1) inverse[a] = b;
            if (a == b) {
                squares[a] = value;
                square_roots[value] = a;
                as_roots[value ^ a] = a;
            }
        }
    }
}

struct Polynomial {
    std::array<Element, 9> c{};
    int degree = -1;

    void trim() {
        while (degree >= 0 && !c[degree]) --degree;
    }
    void make_monic() {
        trim();
        if (degree < 0) throw std::runtime_error("unexpected zero polynomial");
        const auto scale = multiply[inverse[c[degree]]];
        for (int i = 0; i <= degree; ++i) c[i] = scale[c[i]];
    }
    Element evaluate(Element x) const {
        Element result = 0;
        for (int i = degree; i >= 0; --i) result = multiply[x][result] ^ c[i];
        return result;
    }
    Mask mask() const {
        Mask result = 0;
        for (int i = degree; i >= 0; --i) result = (result << 10) | c[i];
        return result;
    }
};

Polynomial unpack(Mask mask) {
    if (!mask || mask >> 50) throw std::runtime_error("expected a nonzero polynomial of degree at most four");
    Polynomial p;
    while (mask) {
        p.c[++p.degree] = mask % q;
        mask >>= 10;
    }
    return p;
}

Polynomial divide(Polynomial &dividend, const Polynomial &divisor) {
    Polynomial quotient;
    quotient.degree = dividend.degree - divisor.degree;
    while (dividend.degree >= divisor.degree) {
        const int shift = dividend.degree - divisor.degree;
        const Element scale = multiply[dividend.c[dividend.degree]][inverse[divisor.c[divisor.degree]]];
        quotient.c[shift] = scale;
        for (int i = 0; i <= divisor.degree; ++i)
            dividend.c[shift+i] ^= multiply[scale][divisor.c[i]];
        dividend.trim();
    }
    return quotient;
}

Polynomial exact_quotient(Polynomial dividend, const Polynomial &divisor) {
    const auto quotient = divide(dividend, divisor);
    if (dividend.degree >= 0) throw std::runtime_error("inexact quotient");
    return quotient;
}

Polynomial square_mod(const Polynomial &p, const Polynomial &modulus) {
    Polynomial result;
    result.degree = 2*p.degree;
    for (int j = 0; j <= p.degree; ++j) result.c[2*j] = squares[p.c[j]];
    divide(result, modulus);
    return result;
}

void remove_root(Polynomial &p, Element root, Exponent weight) {
    const auto factor = unpack(q + root);
    while (p.degree >= 1 && !p.evaluate(root)) {
        p = exact_quotient(p, factor);
        exponents[q + root] += weight;
    }
}

void factor_rootless(const Polynomial &p, Exponent weight) {
    if (p.degree == 0) return;
    if (p.degree == 2 || p.degree == 3) {
        exponents[p.mask()] += weight;
        return;
    }
    if (p.degree != 4) throw std::runtime_error("unexpected rootless polynomial");
    if (!p.c[3] && !p.c[1]) {
        const Mask root = q*q + q*square_roots[p.c[2]] + square_roots[p.c[0]];
        exponents[root] += 2*weight;
        return;
    }

    // A squarefree rootless quartic either is irreducible or splits over F_(q^2).
    const auto x = unpack(q);
    auto xq = x;
    for (int i = 0; i < 10; ++i) xq = square_mod(xq, p);
    auto xqq = xq;
    for (int i = 0; i < 10; ++i) xqq = square_mod(xqq, p);
    if (xqq.mask() != q) {
        exponents[p.mask()] += weight;
        return;
    }

    // On the two conjugate root pairs X^q+X takes their traces. If the
    // traces coincide, X^{q+1} distinguishes the pairs by their norms.
    auto pair_value = xq;
    pair_value.c[1] ^= 1;
    pair_value.trim();
    Element sum = p.c[3], product;
    if (sum) {
        auto constant = square_mod(pair_value, p);
        for (int i = 0; i <= pair_value.degree; ++i)
            constant.c[i] ^= multiply[sum][pair_value.c[i]];
        constant.degree = std::max(constant.degree, pair_value.degree);
        constant.trim();
        if (constant.degree > 0) throw std::runtime_error("nonconstant trace product");
        product = constant.c[0];
    } else {
        if (pair_value.degree != 0) throw std::runtime_error("nonconstant common trace");
        sum = p.c[2] ^ squares[pair_value.c[0]];
        product = p.c[0];
        Polynomial norm;
        norm.degree = xq.degree+1;
        for (int i = 0; i <= xq.degree; ++i) norm.c[i+1] = xq.c[i];
        divide(norm,p);
        pair_value = norm;
    }
    if (!sum) throw std::runtime_error("two identical quadratic factors");
    const Element argument = multiply[product][inverse[squares[sum]]];
    const Element root = multiply[sum][as_roots[argument]];
    if ((squares[root] ^ multiply[sum][root]) != product)
        throw std::runtime_error("invalid trace or norm pair");
    pair_value.c[0] ^= root;
    pair_value.trim();
    auto divisor = p;
    while (pair_value.degree >= 0) {
        divide(divisor,pair_value);
        std::swap(divisor,pair_value);
    }
    divisor.make_monic();
    if (divisor.degree != 2) throw std::runtime_error("invalid quadratic gcd");
    exponents[divisor.mask()] += weight;
    exponents[exact_quotient(p,divisor).mask()] += weight;
}

void pencil(Polynomial a, Polynomial b, Polynomial compact, Exponent weight) {
    std::array<Polynomial, q+1> members;
    for (unsigned t = 0; t < q; ++t) {
        auto &p = members[t];
        p.degree = std::max(a.degree,b.degree);
        for (int j = 0; j <= p.degree; ++j) p.c[j] = a.c[j] ^ multiply[t][b.c[j]];
        p.make_monic();
    }
    members[q] = b;
    members[q].make_monic();
    compact.make_monic();

    // A base-field root belongs to exactly one member, including the member b.
    for (Element z = 0; z < q; ++z) {
        const Element az = a.evaluate(z), bz = b.evaluate(z);
        if (!az && !bz) throw std::runtime_error("common pencil root");
        remove_root(members[bz ? multiply[az][inverse[bz]] : q],z,weight);
        remove_root(compact,z,-weight*q);
    }
    for (const auto &p : members) factor_rootless(p,weight);
    factor_rootless(compact,-weight*q);
}
}

int main() {
    try {
        initialize_field();
        Exponent weight, budget = std::numeric_limits<Exponent>::max() / (8*q+4);
        Mask a,b,c;
        while (std::cin >> weight) {
            if (!(std::cin >> a >> b >> c) || weight > budget || weight < -budget)
                throw std::runtime_error("invalid pencil or exponent");
            budget -= weight < 0 ? -weight : weight;
            pencil(unpack(a),unpack(b),unpack(c),weight);
        }
        if (!std::cin.eof()) throw std::runtime_error("invalid trailing input");
        std::vector<std::pair<Mask,Exponent>> sorted(exponents.begin(),exponents.end());
        std::sort(sorted.begin(),sorted.end());
        for (const auto &[mask,e] : sorted) if (e) std::cout << mask << " " << e << '\n';
    } catch (const std::exception &err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
