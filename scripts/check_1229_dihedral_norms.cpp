// Reconstruct the Dickson pencils and check binary norm identities at the certified x.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
using std::array;
using std::vector;

GF2X binary(const ZZ &v) {
    GF2X f;
    for (int i = 0; i < NumBits(v); ++i)
        if (bit(v, i))
            SetCoeff(f, i);
    return f;
}

ZZ mask(const GF2X &f) {
    ZZ v(0);
    for (int i = 0; i <= deg(f); ++i)
        if (IsOne(coeff(f, i)))
            SetBit(v, i);
    return v;
}

GF2EX dickson(int m, const GF2EX &a, const GF2EX &b) {
    GF2EX previous, current = a, b2 = sqr(b);
    if (!m)
        return previous;
    for (int i = 2; i <= m; ++i) {
        auto next = a * current + b2 * previous;
        previous = current;
        current = next;
    }
    return current;
}

GF2X coefficient_norm(GF2EX f, int degree) {
    if (IsZero(f))
        throw std::runtime_error("vanishing norm polynomial");
    MakeMonic(f);
    auto product = f;
    for (int j = 1; j < degree; ++j) {
        for (int i = 0; i <= deg(f); ++i)
            SetCoeff(f, i, sqr(coeff(f, i)));
        product *= f;
    }
    GF2X result;
    for (int i = 0; i <= deg(product); ++i) {
        const auto &a = coeff(product, i);
        if (IsOne(a))
            SetCoeff(result, i);
        else if (!IsZero(a))
            throw std::runtime_error("norm failed to descend to F2");
    }
    return result;
}

GF2EX combine(const GF2EX &u, const GF2EX &v, GF2E c, const GF2EX &denominator) {
    if (IsZero(c))
        return u + v;
    return sqr(u + v) + c * u * v + sqr(c * denominator);
}

void list_factors(std::ostream &out, const GF2X &f) {
    auto factors = CanZass(f);
    out << ' ' << factors.length();
    for (const auto &term : factors)
        out << ' ' << mask(term.a) << ' ' << term.b;
}

struct Pencil {
    int j, a, b, c, alpha, beta, gamma, delta, d, mp, mm;
};

void pencils(const GF2XModulus &field, bool archived) {
    int size;
    std::cin >> size;
    if (size < 1 || (archived && size != 619))
        throw std::runtime_error("unexpected pencil count");
    vector<Pencil> rows(size);
    for (auto &w : rows)
        std::cin >> w.j >> w.a >> w.b >> w.c >> w.alpha >> w.beta >> w.gamma >> w.delta >> w.d >> w.mp >>
            w.mm;
    if (!std::cin)
        throw std::runtime_error("truncated pencil list");
    for (const auto &w : rows) {
        const std::array<int, 5> coefficients{w.c, w.alpha, w.beta, w.gamma, w.delta};
        if (w.j < 1 || w.j > 14 || w.a <= 0 || w.b <= 0 ||
            (w.d != 1 && w.d != 2 && w.d != 4) ||
            std::any_of(coefficients.begin(), coefficients.end(), [](int c) { return c < 0 || c >= 16; }))
            throw std::runtime_error("invalid Dickson pencil parameters");
        const long long qa = (1LL << w.j) * w.a;
        if (w.mp != qa + w.b || w.mm != (qa > w.b ? qa - w.b : w.b - qa) || !w.mm)
            throw std::runtime_error("inconsistent Dickson indices");
    }
    GF2EContext context(binary(ZZ(19)));
    const auto denominator = binary(ZZ(10));
    std::set<std::pair<ZZ, ZZ>> seen;
#pragma omp parallel
    {
        context.restore();
        array<GF2E, 16> E;
        for (int i = 0; i < 16; ++i)
            E[i] = to_GF2E(binary(ZZ(i)));
        const GF2EX x(1, E[1]), one(0, E[1]);
        const auto h0 = power(x, 5) + sqr(x) + one, h1 = power(x, 3) + x;
#pragma omp for schedule(dynamic, 4)
        for (int i = 0; i < size; ++i) {
            auto [j, a, b, c, al, be, ga, de, d, mp, mm] = rows[i];
            const int q = 1 << j, z = 1 << std::max(10 - j, 0), height = 1 << std::max(j - 10, 0);
            const int degree = std::max(q * a, b), multiplicity = c ? 2 : 1;
            const auto A = E[al] * x + E[be], B = E[ga] * x + E[de];
            auto s = power(dickson(a, A, B), q) * power(B, degree - q * a);
            auto t = dickson(b, A, B) * power(B, degree - b);
            auto source = coefficient_norm(combine(s, t, E[c], power(B, degree)), d);
            const auto h = power(h0, z), k = power(h1, z), v = power(x, height);
            const auto u1 = power(E[al], height) * h + power(E[be], height) * k;
            const auto u2 = power(E[ga], height) * h + power(E[de], height) * k;
            const auto v1 = power(E[al], height * q) * v + power(E[be], height * q);
            const auto v2 = power(E[ga], height * q) * v + power(E[de], height * q);
            const auto ub = power(u2, b), va = power(v2, a);
            auto numerator = coefficient_norm(
                combine(dickson(b, u1, u2) * va, dickson(a, v1, v2) * ub, power(E[c], height), ub * va),
                d);
            auto lead = coefficient_norm(B, d);
            auto rhs =
                MulMod(source % field, PowerMod(lead, multiplicity * std::min(q * a, b), field), field);
            rhs = MulMod(PowerMod(rhs, height, field),
                         PowerMod(denominator, long(q) * multiplicity * z * b * d, field), field);
            if (PowerMod(numerator % field, q, field) != rhs)
                throw std::runtime_error("ordinary Dickson norm identity failed");
            std::ostringstream record;
            record << i;
            list_factors(record, source);
            list_factors(record, numerator);
#pragma omp critical
            {
                if (!seen.emplace(mask(source), mask(numerator)).second)
                    throw std::runtime_error("duplicate norm pair");
                std::cout << record.str() << '\n';
            }
        }
    }
}

void binary_circle_identities(const GF2XModulus &field) {
    const auto h1 = binary(ZZ(10));
    std::string line;
    std::getline(std::cin, line);
    int count = 0;
    while (std::getline(std::cin, line)) {
        std::istringstream stream(line);
        int center, radius, d, source_count;
        stream >> center >> radius >> d >> source_count;
        GF2X source(0, 1), numerator(0, 1);
        ZZ mask;
        int exponent, factors = 0;
        while (stream >> mask >> exponent) {
            if (exponent <= 0)
                throw std::runtime_error("invalid circle multiplicity");
            auto f = binary(mask);
            if (!IterIrredTest(f))
                throw std::runtime_error("reducible circle factor");
            auto &value = factors++ < source_count ? source : numerator;
            value = MulMod(value, PowerMod(f, exponent, field), field);
        }
        if (factors <= source_count ||
            PowerMod(numerator, 4096, field) !=
                MulMod(PowerMod(source, 4, field), PowerMod(h1, 4096 * d, field), field))
            throw std::runtime_error("ordinary circle norm identity failed");
        ++count;
    }
    if (count != 72)
        throw std::runtime_error("incomplete circle identities");
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    ZZ modulus;
    std::cin >> modulus;
    const GF2XModulus field(binary(modulus));
    if (std::string(argv[1]) == "pencils" || std::string(argv[1]) == "pencil-list")
        pencils(field, std::string(argv[1]) == "pencils");
    else if (std::string(argv[1]) == "circles")
        binary_circle_identities(field);
    else
        return 1;
}
