// Expand projective q=256 norms in any binary half field containing F256.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace NTL;

GF2X unpack(const ZZ& n) {
    if (n < 0) throw std::invalid_argument("negative polynomial mask");
    std::vector<unsigned char> bytes(NumBytes(n));
    BytesFromZZ(bytes.data(), n, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

ZZ pack(const GF2X& p) {
    std::vector<unsigned char> bytes(NumBytes(p));
    BytesFromGF2X(bytes.data(), p, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

GF2E frobenius(GF2E value, long steps) {
    for (long j = 0; j < steps; ++j) sqr(value, value);
    return value;
}

void expand(const ZZ& mask, const std::array<ZZ,4>& entries) {
    GF2X modulus = unpack(mask);
    long degree = deg(modulus), m = degree/2;
    if (degree <= 0 || degree%16 || !IterIrredTest(modulus))
        throw std::invalid_argument("expected a binary irreducible of degree divisible by 16");
    GF2E::init(modulus);
    std::array<GF2E,4> matrix;
    for (size_t i = 0; i < matrix.size(); ++i) {
        if (entries[i] < 0 || NumBits(entries[i]) > degree)
            throw std::invalid_argument("noncanonical matrix entry");
        matrix[i] = to_GF2E(unpack(entries[i]));
        if (frobenius(matrix[i], m) != matrix[i])
            throw std::invalid_argument("matrix outside the half field");
    }
    const auto& [a,b,c,d] = matrix;
    if (IsZero(a*d+b*c)) throw std::invalid_argument("singular projectivity");
    const GF2E z = to_GF2E(GF2X(1,1));
    GF2EX t;
    SetX(t);
    const GF2EX h1 = sqr(t), h0 = power(t,6)+power(t,5)+h1+t+1;
    const GF2EX compact = (a*h0+b*h1)*(frobenius(c,8)*t+frobenius(d,8))
                        + (c*h0+d*h1)*(frobenius(a,8)*t+frobenius(b,8));
    const GF2EX target = (t+z)*(t+frobenius(z,m));
    GF2EX residual, rem;
    DivRem(residual, rem, compact, target);
    if (IsZero(residual) || !IsZero(rem)) throw std::invalid_argument("missing quadratic target");

    std::map<ZZ, long> terms;
    GF2XModulus ambient(modulus);
    auto record = [&](const GF2E& point, long weight) {
        if (frobenius(point,m) != point) throw std::invalid_argument("point outside the half field");
        const GF2X p = MinPolyMod(rep(point), ambient, m);
        if (m % deg(p)) throw std::logic_error("unexpected minimal-polynomial degree");
        terms[pack(p)] += weight*(m/deg(p));
    };
    MakeMonic(residual);
    for (const auto& item : CanZass(residual)) {
        if (deg(item.a) != 1) throw std::invalid_argument("residual does not split");
        record(coeff(item.a,0), -256*item.b);
    }
    const ZZ exponent = (power2_ZZ(degree)-1)/255;
    GF2E generator;
    for (ZZ candidate(2); ; ++candidate) {
        generator = power(to_GF2E(unpack(candidate)), exponent);
        if (!IsOne(power(generator,85)) && !IsOne(power(generator,51))
                && !IsOne(power(generator,15))) break;
    }
    auto finite = [&](const GF2E& slope) {
        if (!IsZero(a+slope*c)) record((b+slope*d)/(a+slope*c), 1);
    };
    finite(GF2E(0));
    GF2E slope(1);
    for (int i = 0; i < 255; ++i, slope *= generator) finite(slope);
    if (!IsOne(slope)) throw std::logic_error("invalid subfield generator");
    if (!IsZero(c)) record(d/c,1);
    for (const auto& [child, weight] : terms)
        if (weight) std::cout << mask << ' ' << child << ' ' << weight << '\n';
}

int main() {
    try {
        ZZ mask;
        while (std::cin >> mask) {
            std::array<ZZ,4> entries;
            for (auto& v : entries)
                if (!(std::cin >> v)) throw std::invalid_argument("missing matrix entry");
            expand(mask,entries);
        }
        if (!std::cin.eof()) throw std::invalid_argument("malformed binary mask");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
