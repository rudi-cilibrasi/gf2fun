// Enumerate all q=4096 norm circles through one octic root whose numerator splits.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Element = std::uint32_t;
constexpr Element q = 4096, size = q * q, order = size - 1, modulus = size + 27;
std::vector<Element> powers(2 * order), logarithms(size), conjugate(size), subfield, minimal(size);

Element multiply(Element x, Element y) { return x && y ? powers[logarithms[x] + logarithms[y]] : 0; }
Element divide(Element x, Element y) {
    if (!y)
        throw std::runtime_error("zero denominator");
    return x ? powers[logarithms[x] + order - logarithms[y]] : 0;
}
Element power(Element x, std::uint64_t e) { return x ? powers[logarithms[x] * e % order] : 0; }
Element square(Element x) { return multiply(x, x); }

Element minimal_polynomial(Element t) {
    if (minimal[t])
        return minimal[t];
    std::array<Element, 25> poly{1};
    Element u = t;
    int d = 0;
    do {
        for (int j = ++d; j >= 0; --j)
            poly[j] = (j ? poly[j - 1] : 0) ^ multiply(u, poly[j]);
        u = square(u);
    } while (u != t);
    Element mask = 0;
    for (int i = 0; i <= d; ++i) {
        if (poly[i] > 1)
            throw std::runtime_error("minimal polynomial did not descend");
        mask |= poly[i] << i;
    }
    do {
        minimal[u] = mask;
        u = square(u);
    } while (u != t);
    return mask;
}

std::map<Element, int> norm_factors(const std::vector<Element> &roots, int field_degree) {
    std::map<Element, int> factors;
    for (auto u : roots)
        ++factors[minimal_polynomial(u)];
    for (auto &[mask, e] : factors) {
        int degree = 31 - __builtin_clz(mask);
        if (field_degree * e % degree)
            throw std::runtime_error("nonintegral norm multiplicity");
        e = field_degree * e / degree;
    }
    return factors;
}

// Solve eB+f*bar(B)=d over F_(q^2), with B the fourth power of the center.
// The singular consistent system is one affine F_q-line, or the whole field.
template <class Root, class Universal>
void enumerate(Element a, Element trace_one, Root add, Universal all_centers) {
    const Element norm_a = multiply(a, conjugate[a]);
    for (Element t = 0; t < size; ++t) {
        const Element t2 = square(t), v = square(t2), h1 = multiply(t, t2) ^ t,
                      h0 = multiply(t, v) ^ t2 ^ 1;
        if (!h1) {
            add(conjugate[v], t);
            continue;
        }
        const Element r = divide(h0, h1), e = v ^ conjugate[a], f = r ^ a, d = multiply(r, v) ^ norm_a;
        const Element det = multiply(e, conjugate[e]) ^ multiply(f, conjugate[f]);
        if (det) {
            add(divide(multiply(d, conjugate[e]) ^ multiply(f, conjugate[d]), det), t);
        } else if (!e && !f) {
            if (!d)
                all_centers(t);
        } else {
            // Norm(e/f)=1. Choose s with bar(s)/s=e/f. Substituting B=s*z
            // gives z+bar(z)=h, whose solutions are trace_one*h+F_q.
            const Element k = divide(e, f), s = k == 1 ? 1 : 1 ^ conjugate[k];
            const Element h = divide(d, multiply(e, s));
            if (h == conjugate[h]) {
                const auto start = multiply(trace_one, h);
                for (auto z : subfield)
                    add(multiply(s, start ^ z), t);
            }
        }
    }
}

int main() {
    Element x = 1;
    for (Element i = 0; i < order; ++i) {
        if (i && x == 1)
            throw std::runtime_error("the degree-24 field polynomial is not primitive");
        logarithms[x] = i;
        powers[i] = powers[i + order] = x;
        x <<= 1;
        if (x & size)
            x ^= modulus;
    }
    if (x != 1)
        return 1;
    Element trace_one = 0, a = 0;
    for (Element t = 0; t < size; ++t) {
        conjugate[t] = power(t, q);
        if (t == conjugate[t])
            subfield.push_back(t);
        if ((t ^ conjugate[t]) == 1)
            trace_one = t;
    }
    for (int j = 0; j < 255 && !a; ++j) {
        Element t = powers[j * (order / 255)], z = 0;
        for (int i = 8; i >= 0; --i)
            z = multiply(z, t) ^ ((0x15f >> i) & 1);
        if (!z)
            a = t;
    }
    if (!a || !trace_one || subfield.size() != q)
        return 1;
    std::vector<std::uint8_t> counts(size);
    int universal = 0;
    enumerate(
        a, trace_one,
        [&](Element b, Element) {
            if (b != a)
                ++counts[b];
        },
        [&](Element) { ++universal; });
    std::array<long, 10> histogram{};
    std::map<Element, std::vector<Element>> split;
    for (Element b = 0; b < size; ++b)
        if (b != a) {
            // The pole t=1 is a double zero only at B=1. Every other finite zero is simple.
            int total = counts[b] + universal + (b == 1);
            if (total > 9)
                throw std::runtime_error("too many roots");
            ++histogram[total];
            if (total == 9)
                split[b] = {};
        }
    const std::array<long, 10> expected{6172679, 6172780, 3080385, 1032270, 256287,
                                        53120,   7821,    1801,    0,       72};
    if (histogram != expected)
        throw std::runtime_error("incorrect split-circle census");
    enumerate(
        a, trace_one,
        [&](Element b, Element t) {
            if (b != a && counts[b] + universal + (b == 1) == 9)
                split[b].push_back(t);
        },
        [&](Element t) {
            for (auto &entry : split)
                entry.second.push_back(t);
        });
    std::vector<Element> unit_circle(q + 1);
    for (unsigned i = 0; i <= q; ++i)
        unit_circle[i] = powers[i * (q - 1)];
    for (auto &[b, roots] : split) {
        if (b == 1)
            roots.push_back(1);
        if (roots.size() != 9)
            return 1;
        Element radius = multiply(a ^ b, conjugate[a ^ b]);
        for (auto t : roots) {
            const Element h0 = power(t, 5) ^ square(t) ^ 1, h1 = power(t, 3) ^ t;
            if (multiply(h0 ^ multiply(b, h1), power(t, 4) ^ conjugate[b]) != multiply(radius, h1))
                throw std::runtime_error("invalid root of the original degree-nine numerator");
        }
        Element center = power(b, 1 << 22), original_radius = power(radius, 1 << 22);
        int d = 1;
        while (power(b, 1 << d) != b || power(radius, 1 << d) != radius)
            ++d;
        if (24 % d)
            return 1;
        const Element scale = power(original_radius, q / 2);
        std::vector<Element> source;
        for (auto u : unit_circle) {
            Element t = center ^ multiply(scale, u);
            if (multiply(t ^ center, conjugate[t ^ center]) != original_radius)
                throw std::runtime_error("invalid source circle root");
            source.push_back(t);
        }
        auto sf = norm_factors(source, d), jf = norm_factors(roots, d);
        if (!sf.count(0x15f))
            return 1;
        std::cout << b << ' ' << radius << ' ' << d << ' ' << sf.size();
        for (auto [p, e] : sf)
            std::cout << ' ' << p << ' ' << e;
        for (auto [p, e] : jf)
            std::cout << ' ' << p << ' ' << e;
        std::cout << '\n';
    }
}
