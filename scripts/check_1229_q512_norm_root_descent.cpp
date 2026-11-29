// Replay q=256, q=512 or q=1024 projective norm equations in quaternary model 21149.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

GF2X from_integer(const ZZ& z) {
    std::vector<unsigned char> bytes(NumBytes(z));
    BytesFromZZ(bytes.data(), z, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

ZZ as_integer(const GF2X& p) {
    std::vector<unsigned char> bytes(NumBytes(p));
    BytesFromGF2X(bytes.data(), p, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

GF2E frobenius(GF2E x, long bits) {
    for (long i = 0; i < bits; ++i) sqr(x, x);
    return x;
}

GF2E scalar_generator(long degree, long q) {
    const long order = q-1;
    const ZZ exponent = (power2_ZZ(degree)-1)/order;
    std::vector<long> primes;
    if (q == 256) primes = {3,5,17};
    else if (q == 512) primes = {7,73};
    else primes = {3,11,31};
    for (long i = 2; ; ++i) {
        GF2E a = power(to_GF2E(from_integer(to_ZZ(i))), exponent);
        bool primitive = !IsZero(a);
        for (const auto p : primes)
            if (IsOne(power(a,order/p))) primitive = false;
        if (primitive)
            return a;
    }
}

struct Poly {
    GF2X a, b;
    long degree() const {return std::max(deg(a),deg(b));}
    int coeff_at(long n) const {return IsOne(coeff(a,n)) + 2*IsOne(coeff(b,n));}
    void add_shift(const Poly& f, int s, long d) {
        if (!s) return;
        const GF2X p = (s == 1 ? f.a : s == 2 ? f.b : f.a+f.b);
        const GF2X q = (s == 1 ? f.b : s == 2 ? f.a+f.b : f.a);
        a += p << d; b += q << d;
    }
};

// Monic gcd over F4 of the binary polynomial p and term + omega.
Poly quaternary_factor(const GF2X& p, const GF2X& term) {
    static const int divide[4][4] = {{0,0,0,0},{0,1,3,2},{0,2,1,3},{0,3,2,1}};
    Poly s{p,GF2X{}}, v{term,GF2X(0,1)};
    while (v.degree() >= 0) {
        const long d = v.degree();
        const int sec = v.coeff_at(d);
        for (long j = s.degree(); j >= d; --j)
            s.add_shift(v,divide[s.coeff_at(j)][sec],j-d);
        std::swap(s,v);
    }
    Poly result;
    result.add_shift(s,divide[1][s.coeff_at(s.degree())],0);
    return result;
}

// Recover the quaternary minimal polynomial of z in the chosen embedding of F4.
Poly minimal_polynomial(const GF2E& z, const GF2E& omega, long level) {
    const GF2XModulus native(GF2E::modulus());

    const auto f=MinPolyMod(rep(z),native,level);
    const long d=deg(f);
    if (level%d) throw std::logic_error("child degree");
    if(d%2) return Poly{f,GF2X{}};
    level=d;
    const ZZ exp = (power2_ZZ(level)-1)/3;
    const GF2XModulus dyadic(f);
    for (long j=1; ; ++j) {
        const auto shift = from_integer(to_ZZ(j));
        const auto fl = PowerMod(shift,exp,dyadic);
        if (IsOne(fl) || IsZero(fl)) continue;
        const auto g = power(to_GF2E(CompMod(shift,rep(z),native)),exp);
        if (g != omega && g!=omega+1) throw std::runtime_error("invalid primitive coefficient");
        auto lift=fl;
        if (g!=omega) SetCoeff(lift,0,!IsOne(ConstTerm(lift)));
        auto v=quaternary_factor(f,lift);
        if (v.degree()!=level/2) throw std::runtime_error("wrong F4 cardinality");
        // A binary Frobenius orbit of size n has quaternary
        // Frobenius period n/2. Any monic dyadic polynomial of this degree
        // vanishing at z therefore is irreducible over F4.
        const auto null = CompMod(v.a,rep(z),native) +
                          MulMod(rep(omega),CompMod(v.b,rep(z),native),native);
        if (!IsZero(null)) throw std::runtime_error("dyadic divisor does not contain the sample point");
        return v;
    }
}


void replay(const Poly& parent, const std::array<ZZ, 4>& matrix,
            bool compact_only, bool vertical, long q_bits) {
    const long q = 1L << q_bits;
    const bool squared_source = q == 1024;
    const long argument_power = q == 256 ? 2 : 1;
    const bool twist_constants = q_bits % 2 != 0;
    const long d = parent.degree();
    if (d <= 0 || d % 2 || d % q_bits) throw std::runtime_error("half field lacks a required subfield");
    const GF2X f = sqr(parent.a) + parent.a*parent.b + sqr(parent.b);
    if (deg(f) != 2*d || !IterIrredTest(f)) throw std::runtime_error("invalid parent norm");
    GF2E::init(f);
    GF2XModulus ambient(f);
    // For y=x^q the target factor over F4 has coefficients raised to q.
    const auto constant_numerator = twist_constants ? parent.a + parent.b : parent.a;
    const auto omega = to_GF2E(MulMod(constant_numerator % f, InvMod(parent.b, f), ambient));
    if (!IsZero(sqr(omega) + omega + 1)) throw std::runtime_error("incorrect F4 embedding");
    std::array<GF2E, 4> M;
    for (int i = 0; i < 4; ++i) {
        M[i] = to_GF2E(from_integer(matrix[i]));
        if (frobenius(M[i], d) != M[i]) throw std::runtime_error("projectivity outside half field");
    }
    const auto& [a, b, c, e] = M;
    if (!vertical && IsZero(a*e + b*c)) throw std::runtime_error("singular projectivity");
    GF2EX y;
    SetX(y);
    GF2EX h0;
    for (int j = 0; j <= 4; ++j) {
        int coefficient = (669 >> (2*j)) & 3;
        const auto digit = GF2E(coefficient & 1) + (coefficient >> 1)*omega;
        SetCoeff(h0, argument_power*j, squared_source ? sqr(digit) : digit);
    }
    GF2EX h1 = sqr(y) + y;
    if (argument_power == 2) h1 = sqr(h1);
    const GF2EX aq = frobenius(a,q_bits)*y + frobenius(b,q_bits);
    const GF2EX cq = frobenius(c,q_bits)*y + frobenius(e,q_bits);
    GF2EX compact;
    if (vertical) compact = h0+a*h1;
    else if (squared_source)
        compact = (sqr(a)*h0+sqr(b)*h1)*sqr(cq) + (sqr(c)*h0+sqr(e)*h1)*sqr(aq);
    else compact = (a*h0+b*h1)*cq + (c*h0+e*h1)*aq;
    const GF2E alpha = to_GF2E(GF2X(1, 1));
    const GF2EX quadratic = (y+alpha)*(y+frobenius(alpha,d));
    GF2EX residual, rem;
    DivRem(residual, rem, compact, quadratic);
    const long residual_degree = vertical ? 2 : (squared_source ? 4 : 4*argument_power-1);
    if (!IsZero(rem) || deg(residual) != residual_degree) throw std::runtime_error("incorrect compact factor");
    MakeMonic(residual);
    if (compact_only) {
        GF2EXModulus divisor(residual);
        GF2EX test = y % residual;
        for (long i = 0; i < d; ++i) SqrMod(test, test, divisor);
        if (!IsZero((test + y) % residual)) throw std::runtime_error("residual has a missing half-field root");
        return;
    }
    auto record = [&](const GF2E& z, int sign) {
        if (frobenius(z,d) != z) throw std::runtime_error("point outside the half field");
        auto p = minimal_polynomial(z, omega, d);
        if (sign < 0 && twist_constants) p.a += p.b;
        if (d % (2*p.degree())) throw std::runtime_error("incorrect orbit degree");
        std::cout << sign << ' ' << d/(2*p.degree()) << ' ' << as_integer(p.a) << ' ' << as_integer(p.b) << '\n';
    };
    const auto roots = FindRoots(residual);
    if (roots.length() != residual_degree) throw std::runtime_error("residual does not split");
    for (const auto& root : roots) {
        if (!IsZero(eval(residual,root))) throw std::runtime_error("invalid residual root");
        record(root, -1);
    }
    if (vertical) {
        record(a, 1);
        return;
    }
    auto finite = [&](const GF2E& slope) {
        const auto denominator = a+slope*c;
        if (!IsZero(denominator)) record((b+slope*e)/denominator, 1);
    };
    finite(GF2E(0));
    const auto generator = scalar_generator(2*d, q);
    GF2E slope(1);
    for (int i = 0; i < q-1; ++i, slope *= generator) finite(slope);
    if (!IsOne(slope)) throw std::runtime_error("incorrect source-field generator");
    if (!IsZero(c)) record(e/c, 1);
}

// Check the norm of a signed product against a field element in the original model.
void field_product() {
    ZZ modulus, omega_mask, target;
    if (!(std::cin >> modulus >> omega_mask >> target)) throw std::runtime_error("missing field header");
    const GF2X f = from_integer(modulus), omega = from_integer(omega_mask);
    if (deg(f) != 2458) throw std::runtime_error("wrong degree for the original model");
    const GF2XModulus field(f);
    std::map<long, GF2X> groups;
    ZZ a, b;
    long exponent, count = 0;
    while (std::cin >> a >> b >> exponent) {
        ++count;
        auto group = groups.try_emplace(exponent, GF2X(0, 1)).first;
        GF2X factor = from_integer(a) + MulMod(omega, from_integer(b), field);
        MulMod(group->second, group->second, factor, field);
    }
    if (!std::cin.eof()) throw std::runtime_error("malformed row");
    GF2X product(0, 1);
    for (const auto& [e, element] : groups)
        MulMod(product, product, PowerMod(element, e, field), field);
    GF2X conjugate = product;
    for (int i = 0; i < 1229; ++i) SqrMod(conjugate, conjugate, field);
    if (MulMod(product, conjugate, field) != from_integer(target)) throw std::runtime_error("whole norm product mismatch");
    std::cout << count << '\n';
}

int main(int argc, char** argv) {
    SetSeed(ZZ(17));
    const std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "--field-product") { field_product(); return 0; }
    if (!mode.empty() && mode != "--compact" && mode != "--vertical" && mode != "--q1024" && mode != "--q256")
        throw std::runtime_error("unknown replay mode");
    long count = 0;
    ZZ a, b;
    while (std::cin >> a >> b) {
        std::array<ZZ, 4> matrix{};
        for (size_t i = 0; i < (mode == "--vertical" ? 1 : 4); ++i)
            if (!(std::cin >> matrix[i])) throw std::runtime_error("missing matrix entry");
        replay({from_integer(a), from_integer(b)}, matrix, mode == "--compact", mode == "--vertical", mode == "--q256" ? 8 : (mode == "--q1024" ? 10 : 9));
        ++count;
    }
    if (!count || !std::cin.eof()) throw std::runtime_error("missing or invalid factor");
    if (mode == "--compact") std::cout << count << '\n';
}
