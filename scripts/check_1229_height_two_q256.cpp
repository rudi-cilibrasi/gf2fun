// Replay the two q=256 Seroussi pencils. Input: d, absolute modulus,
// packed B-place, index, four matrix coefficients as absolute binary masks.
#define HEIGHT_TWO_PLACE_HALVES_LIBRARY
#include "check_1229_height_two_place_halves.cpp"
#include <omp.h>

namespace {
void demand(bool condition, const char* message) {
    if (!condition) throw std::logic_error(message);
}

// Four-bit linear tables for the fixed absolute Frobenius operations used
// thousands of times when multiplying all child conjugates to a B-polynomial.
class BinaryFrobenius {
    long words;
    std::vector<unsigned long> table;
    unsigned long* row(long block, long digit) {
        return table.data()+(16*block+digit)*words;
    }
public:
    explicit BinaryFrobenius(long bits)
        : words((GF2E::degree()+NTL_BITS_PER_LONG-1)/NTL_BITS_PER_LONG),
          table(((GF2E::degree()+3)/4)*16*words) {
        const GF2E base = frobenius(to_GF2E(GF2X(1,1)), bits);
        GF2E power(1);
        for (long block=0; 4*block<GF2E::degree(); ++block) {
            for (long bit=0; bit<4 && 4*block+bit<GF2E::degree(); ++bit) {
                const GF2X& p = rep(power);
                std::copy_n(p.xrep.elts(), p.xrep.length(), row(block, 1<<bit));
                power *= base;
            }
            for (long value=1; value<16; ++value) {
                if (!(value & (value-1))) continue;
                auto* out = row(block, value);
                auto* a = row(block, value & (value-1));
                auto* b = row(block, value & -value);
                for (long i=0; i<words; ++i) out[i] = a[i]^b[i];
            }
        }
    }
    GF2E apply(const GF2E& value) const {
        GF2X out;
        out.xrep.SetLength(words);
        unsigned long* dest = out.xrep.elts();
        std::fill_n(dest, words, 0UL);
        const GF2X& p = rep(value);
        for (long i=0; i<p.xrep.length(); ++i) {
            auto v = p.xrep[i];
            for (long block=i*(NTL_BITS_PER_LONG/4); v; v>>=4, ++block) {
                const auto* add = table.data()+(16*block+(v&15))*words;
                for (long j=0; j<words; ++j) dest[j] ^= add[j];
            }
        }
        out.normalize();
        return to_GF2E(out);
    }
};

GF2EX fixed_variable(const GF2EX& f, long bits) {
    GF2EXModulus modulus(f);
    GF2EX x;
    SetX(x);
    for (long i=0; i<bits; ++i) SqrMod(x, x, modulus);
    return x;
}

void check_compact_family(const GF2E& z, const GF2E& zb, const GF2EX& h, long m) {
    GF2EX y;
    SetX(y);
    const GF2E u=eval(h,z), ub=eval(h,zb);
    const GF2E k=(u+ub)/(z+zb), j=(z*u+zb*ub)/(z+zb);
    const GF2EX one = h+k*y+(u+k*z);
    const GF2EX zero = y*h+j*y+(z*u+j*z);
    demand(IsZero(eval(one,z)) && IsZero(eval(zero,z)), "target missing from compact pencil");
    // The unique lower-degree member has four irreducible quadratic factors.
    const GF2EX f1=fixed_variable(one,10*m);
    demand(IsOne(GCD(one,f1+y)) && CompMod(f1,f1,GF2EXModulus(one))==y,
           "wrong deficient compact profile");
    // If infinity belongs to the source then A=0. This determines s=j/k.
    demand(!IsZero(k), "unexpected zero coefficient");
    const GF2EX at_infinity=zero+(j/k)*one;
    const auto step=fixed_variable(at_infinity,10*m);
    const GF2EXModulus mod(at_infinity);
    GF2EX fixed=step;
    const std::array<long,4> expected=(m==512 ? std::array<long,4>{2,6,5,6}
                                               : std::array<long,4>{3,5,3,9});
    for (const long count:expected) {
        demand(deg(GCD(at_infinity,fixed+y))==count, "wrong source-at-infinity profile");
        fixed=CompMod(fixed,step,mod);
    }
    GF2E a=z, b=zb;
    for (long i=1; i<m; ++i) {
        a=frobenius(a,10);
        b=frobenius(b,10);
        demand(a!=z && a!=zb, "short target orbit");
        const auto av=eval(one,a), bv=eval(one,b);
        const auto au=eval(zero,a), bu=eval(zero,b);
        // (zero+s*one)(a)=(zero+s*one)(b)=0 for an s in K precisely
        // when the conjugate pair gives a zero determinant, including infinity.
        demand(au*bv!=bu*av, "second copy of the target B-place");
    }
}

struct Leaf { int sign; long degree; GF2E value; };

void replay() {
    long n, index;
    ZZ binary, parent;
    if (!(std::cin>>n>>binary>>parent>>index) || (n!=256 && n!=1024))
        throw std::invalid_argument("expected one of the two Seroussi places");
    const long m=n/2;
    const GF2X f=from_integer(binary);
    demand(deg(f)==10*n && IterIrredTest(f), "invalid field modulus");
    GF2E::init(f);
    GF2EContext context;
    context.save();
    PlaceHalving model(parent,n);
    GF2EX y;
    SetX(y);
    const GF2EX h=power(y,8)+power(y,4)+ConstTerm(model.denominator);
    const GF2E z=frobenius(to_GF2E(GF2X(1,1)),8), zb=frobenius(z,10*m);
    check_compact_family(z,zb,h,m);

    Matrix matrix;
    for (auto& entry:matrix) {
        ZZ v;
        if (!(std::cin>>v) || v<0 || NumBits(v)>10*n) throw std::invalid_argument("invalid matrix");
        entry=to_GF2E(from_integer(v));
        demand(frobenius(entry,10*m)==entry, "matrix outside half field");
    }
    const auto& [a,b,c,d]=matrix;
    demand(!IsZero(a*d+b*c), "singular matrix");
    const GF2EX numerator=(a*model.numerator+b*h)*linear(frobenius(c,8),frobenius(d,8))
                         +(c*model.numerator+d*h)*linear(frobenius(a,8),frobenius(b,8));
    GF2EX compact, rem;
    DivRem(compact, rem, numerator, (y+z)*(y+zb));
    demand(IsZero(rem) && deg(compact)==7, "incorrect target twist or compact degree");
    MakeMonic(compact);
    demand(deg(GCD(compact,fixed_variable(compact,10*m)+y))==5, "wrong half-field split");

    std::vector<Leaf> leaves;
    auto source = [&](const GF2E& top,const GF2E& bottom) {
        demand(!IsZero(bottom), "infinite source point");
        leaves.push_back({1,m,top/bottom});
    };
    source(b,a);
    source(d,c);
    const GF2E generator=scalar_generator(10*n,8);
    GF2E slope(1);
    for (int i=0; i<255; ++i, slope*=generator) source(b+slope*d,a+slope*c);

    const auto roots=FindRoots(compact);
    demand(roots.length()==7, "incorrect number of compact roots");
    std::vector<GF2E> quadratic;
    for (const auto& v:roots) {
        const GF2E w=frobenius(v,10*n-8);
        demand(frobenius(w,8)==v && IsZero(eval(compact,v)), "incorrect inverse Frobenius");
        if (frobenius(w,10*m)==w) leaves.push_back({-1,m,w});
        else quadratic.push_back(w);
    }
    demand(quadratic.size()==2 && frobenius(quadratic[0],10*m)==quadratic[1],
           "incorrect compact quadratic");
    leaves.push_back({-1,n,quadratic[0]});
    demand(leaves.size()==263, "incorrect number of norm factors");
    std::map<long,BinaryFrobenius> twists;
    for (long h=1; h<n; h*=2) twists.try_emplace(10*h,10*h);
    std::vector<ZZ> packed(leaves.size());
    #pragma omp parallel
    {
        context.restore();
        #pragma omp for schedule(dynamic,1)
        for (size_t i=0; i<leaves.size(); ++i) {
            const auto& leaf=leaves[i];
            demand(twists.at(5*leaf.degree).apply(leaf.value)!=leaf.value, "short B-orbit");
            GF2EX p=y+leaf.value;
            for (long h=1; h<leaf.degree; h*=2) {
                GF2EX next;
                for (long j=0; j<=deg(p); ++j) SetCoeff(next,j,twists.at(10*h).apply(coeff(p,j)));
                p *= next;
            }
            demand(deg(p)==leaf.degree, "wrong norm degree");
            for (long j=deg(p); j>=0; --j) {
                packed[i]<<=10;
                packed[i]+=model.encodings.at(as_integer(rep(coeff(p,j))));
            }
        }
    }
    std::cout<<"parent "<<n<<" "<<index<<" 257 5 1\n";
    for (size_t i=0; i<leaves.size(); ++i)
        std::cout<<leaves[i].sign<<" "<<leaves[i].degree<<" "<<packed[i]<<"\n";
}
} // namespace
int main() {
    try { replay(); }
    catch (const std::exception& e) { std::cerr<<e.what()<<"\n"; return 1; }
}
