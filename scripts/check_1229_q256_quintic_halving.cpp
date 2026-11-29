// Section data for the F4 quintic model used by scripts/check_1229_q256_quintic_halving.py.
// Input rows give (ID, P0, P1, a, b, c, d). The binary polynomial
// D = P0^2 + P0*P1 + P1^2 defines the current field. The matrix entries are
// embedded in this binary field, with their coefficients in the subfield of half the degree.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace NTL;

GF2X bin(const ZZ& n) {
    if (n < 0) throw std::invalid_argument("negative polynomial mask");
    std::vector<unsigned char> bytes(NumBytes(n));
    BytesFromZZ(bytes.data(), n, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}
ZZ encode(const GF2X& f) {
    std::vector<unsigned char> bytes(NumBytes(f));
    BytesFromGF2X(bytes.data(), f, bytes.size());
    return ZZFromBytes(bytes.data(),bytes.size());
}
GF2E frob(GF2E v, int n) {
    while (n--) sqr(v, v);
    return v;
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

Poly dyadic_secant_divisor(const GF2X& p, const GF2X& term) {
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

// Use the degree on the current binary fibre and the zero of the monic
// factor to certify irreducibility directly on each of the resulting rows.
Poly binary_to_datum(const GF2E& z, const GF2E& omega, long level) {
    const GF2XModulus native(GF2E::modulus());
    // Both input coefficient fields have degree 2^k * 19.
    if (level != 1216 && level != 608)
        throw std::runtime_error("unsupported input degree");
    if (frob(z, level) != z || frob(z, level/2) == z || frob(z, level/19) == z)
        throw std::runtime_error("field point has the wrong binary degree");
    const auto f = MinPolyMod(rep(z), native, level);
    if (deg(f)!=level) throw std::runtime_error("nonregular coefficient projection");
    const ZZ exp = (power2_ZZ(level)-1)/3;
    const GF2XModulus dyadic(f);
    for (long j=1; ; ++j) {
        const auto shift = bin(to_ZZ(j));
        const auto fl = PowerMod(shift,exp,dyadic);
        if (IsOne(fl) || IsZero(fl)) continue;
        const auto g = power(to_GF2E(CompMod(shift,rep(z),native)),exp);
        if (g != omega && g!=omega+1) throw std::runtime_error("invalid primitive coefficient");
        auto d=fl;
        if (g!=omega) SetCoeff(d,0,!IsOne(ConstTerm(d)));
        auto v=dyadic_secant_divisor(f,d);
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

void dyadic_row(long row, const GF2E& omega, const std::array<GF2E,4>& matrix) {
    const long ring_degree=deg(GF2E::modulus());const long m=ring_degree/2;
    const GF2E e=to_GF2E(GF2X(1,1)); const auto& [a, b, c, d] = matrix;
    for(const auto& v:matrix) if (frob(v,m)!=v) throw std::runtime_error("section left half field");
    if (IsZero(a*d+b*c)) throw std::runtime_error("singular matrix");
    GF2EX z; SetX(z);
    const auto A=(omega+1)*(power(z,4)+sqr(z)+1)+omega*power(z,5)+power(z,3)+z;
    const auto B=power(z,4)+power(z,3);
    const auto C = (a*A+b*B)*(frob(c,8)*z+frob(d,8)) + (c*A+d*B)*(frob(a,8)*z+frob(b,8));
    const auto flat=(z+e)*(z+frob(e,m));
    GF2EX poly, rem;
    DivRem(poly,rem,C,flat);
    if(!IsZero(rem) || deg(poly)!=4) throw std::runtime_error("improper dyadic residual");
    MakeMonic(poly);const auto out=FindRoots(poly);
    if (out.length()!=4) throw std::runtime_error("dyadic residual did not split");
    auto finish = [&](const GF2E& v,int residual) {
      if (frob(v,m)!=v) throw std::runtime_error("non-real source point");
      const auto f= binary_to_datum(v,omega,m);
      std::cout<<row<<" "<<residual<<" "<<encode(f.a)<<" "<<encode(f.b)<<"\n";
    };
    for (const auto &s:out) {
      if (!IsZero(eval(poly,s))) throw std::runtime_error("failed quaternary cofactor substitution");
      finish(s,1);
    }
    const auto phiC=(power2_ZZ(ring_degree)-1)/255;
    GF2E zero, g;
    for(long q=2; ; q++) {g=power(to_GF2E(bin(to_ZZ(q))),phiC);
      if(!IsZero(g) && !IsOne(power(g,85)) && !IsOne(power(g,51)) && !IsOne(power(g,15)))break;}
    auto solve = [&](const GF2E& s) {
      const auto h=a+s*c;
      if(IsZero(h)) throw std::runtime_error("one of the source points has infinite coordinate");
      finish((b+s*d)/h,0);
    };
    solve(zero);GF2E q(1);for(int i=0;i<255;i++){solve(q);q*=g;}
    if (IsZero(c)) throw std::runtime_error("one of the source points has infinite coordinate");
    finish(d/c,0);
}
int main() {
    try {
        long id; ZZ p,v;
        while (std::cin>>id>>p>>v) {
            const GF2X a=bin(p), b=bin(v), f=a*(a+b)+sqr(b);
            if ((deg(f)!=2432 && deg(f)!=1216) || !IterIrredTest(f))
                throw std::runtime_error("invalid scalar ring input");
            GF2E::init(f);
            const auto omega=to_GF2E(a)/to_GF2E(b);
            if( sqr(omega)+omega!=1 ) throw std::runtime_error("the embedding of omega is invalid");
            std::array<GF2E,4> mat;
            for(auto& x:mat){ZZ cf;if(!(std::cin>>cf)||cf<0||NumBits(cf)>deg(f))
                                throw std::runtime_error("invalid projective field element");
                             x=to_GF2E(bin(cf));}
            dyadic_row(id, omega,mat);
        }
        if(!std::cin.eof())return 1;
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
