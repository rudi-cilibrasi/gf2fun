// Exhaust the numerical-pole candidates from their binary minimal polynomials.
// Build with -O3 -std=c++17 -mpclmul -msse4.1 -fopenmp -lntl.
#define main ordinary_dyadic_main
#include "degree_1229_dyadic.cpp"
#undef main
#include <immintrin.h>
#include <omp.h>

using Word = std::uint64_t;
using DoubleWord = unsigned __int128;
constexpr Word word_mask = (Word(1) << 50)-1;

DoubleWord carryless_product(Word a, Word b) {
    const auto product = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    return (DoubleWord(Word(_mm_extract_epi64(product, 1))) << 64) | Word(_mm_cvtsi128_si64(product));
}

Word first_word(const GF2X& p) { return IsZero(p) ? 0 : p.xrep[0]; }

// Embed the 50-bit polynomial basis in the common 100-bit extension.
class HalfField {
    Word modulus_low, reciprocal_low;
    LinearImage inverse_basis{100};
    std::array<GF2E,50> basis;
    std::array<std::array<std::array<Word,256>,7>,5> powers{};
public:
    explicit HalfField(const GF2XModulus& field) {
        const GF2E x = to_GF2E(GF2X(1,1)), generator = x+frobenius(x,50);
        const GF2X minimal = MinPolyMod(rep(generator), field);
        if (deg(minimal) != 50) throw std::logic_error("invalid half-field generator");
        modulus_low = first_word(minimal) & word_mask;
        reciprocal_low = first_word(GF2X(100,1)/minimal) & word_mask;
        GF2E a(1);
        for (int i = 0; i < 50; ++i, a *= generator) {
            basis[i] = a;
            if (!inverse_basis.insert(rep(a), GF2X(i,1))) throw std::logic_error("dependent basis");
            Word w = Word(1)<<i;
            for (int k = 0; k < 5; ++k) {
                powers[k][i/8][1<<(i%8)] = w;
                for (int j = 0; j < 10; ++j) w = mul(w,w);
            }
            if (w != (Word(1)<<i)) throw std::logic_error("wrong Frobenius period");
        }
        for (auto& transform : powers)
            for (auto& table : transform)
                for (int i = 1; i < 256; ++i) {
                    const int lower = i&(i-1);
                    if (lower) table[i] = table[lower]^table[i^lower];
                }
        for (int i = 0; i < 50; ++i)
            if (element(mul(Word(1)<<i, 15)) != basis[i]*element(15))
                throw std::logic_error("half-field multiplication disagrees with NTL");
    }
    Word bits(const GF2E& a) const {
        GF2E preimage;
        if (!inverse_basis.solve(rep(a), preimage)) throw std::logic_error("element outside half-field");
        return first_word(rep(preimage));
    }
    GF2E element(Word bits) const {
        GF2E r;
        while (bits) {
            r += basis[__builtin_ctzll(bits)];
            bits &= bits-1;
        }
        return r;
    }
    Word mul(Word a, Word b) const {
        const DoubleWord c = carryless_product(a,b);
        const Word high = Word(c>>50);
        // If m is the degree-50 modulus, floor(X^100/m) = X^50 + reciprocal_low.
        // The quotient of c by m depends only on the high 50 coefficients of c.
        const Word quotient = high ^ Word(carryless_product(high,reciprocal_low)>>50);
        return (Word(c) ^ Word(carryless_product(quotient,modulus_low))) & word_mask;
    }
    Word frob(Word x, int count=1) const {
        const auto& t = powers[count];
        return t[0][x&255]^t[1][(x>>8)&255]^t[2][(x>>16)&255]^t[3][(x>>24)&255]
               ^t[4][(x>>32)&255]^t[5][(x>>40)&255]^t[6][x>>48];
    }
    Word norm(Word x) const {
        const Word a = mul(x,frob(x));
        return mul(mul(a,frob(a,2)),frob(x,4));
    }
    Word inv(Word a) const {
        if (!a) throw std::logic_error("division by zero");
        Word b = modulus_low | (Word(1)<<50), u=1, v=0;
        while (a != 1) {
            int k = __builtin_clzll(b)-__builtin_clzll(a);
            if (k < 0) { std::swap(a,b); std::swap(u,v); k = -k; }
            a ^= b<<k;
            u ^= v<<k;
        }
        return u;
    }
    Word pow(Word a, Word e) const {
        Word r=1;
        while (e) {
            if (e & 1) r=mul(r,a);
            a=mul(a,a);
            e>>=1;
        }
        return r;
    }
};

struct Target {
    GF2E alpha;
    Word gamma_invtrace, gamma_constant, beta_invtrace, beta_constant, lambda, bias;
};

struct Pole { Word mask, u, square, uq; };

std::vector<GF2E> representatives(const std::vector<ZZ>& masks, const GF2XModulus& modulus,
                                   const GF2EContext& context) {
    std::vector<GF2E> roots(masks.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (std::size_t i=0; i<masks.size(); ++i) {
        context.restore();
        const GF2X mask = from_integer(masks[i]);
        if (!IterIrredTest(mask) || deg(modulus.f)%deg(mask)) throw std::logic_error("invalid input orbit");
        GF2EX polynomial;
        for (long b=0; b<=deg(mask); ++b) if (IsOne(coeff(mask,b))) SetCoeff(polynomial,b);
        FindRoot(roots[i],polynomial);
        if (MinPolyMod(rep(roots[i]),modulus,deg(mask)) != mask) throw std::logic_error("bad orbit root");
    }
    return roots;
}

int main() {
    ZZ modulus;
    std::size_t ntarget, npole;
    if (!(std::cin >> modulus >> ntarget >> npole) || ntarget == 0 || npole == 0) return 1;
    std::vector<ZZ> masks(ntarget+npole);
    for (auto& m : masks) if (!(std::cin >> m)) return 1;
    const GF2X binary_field = from_integer(modulus);
    if (deg(binary_field) != 100 || !IterIrredTest(binary_field)) return 1;
    const GF2XModulus field(binary_field);
    GF2E::init(binary_field);
    GF2EContext context; context.save();
    const HalfField h(field);
    const auto roots = representatives(masks,field,context);
    std::vector<Target> targets;
    std::vector<Pole> poles;
    for (std::size_t i=0; i<ntarget; ++i) {
        const GF2E a=roots[i], gamma=frobenius(a,90), beta=(power(a,5)+sqr(a)+1)/(power(a,3)+a);
        const GF2E gb=frobenius(gamma,50), bb=frobenius(beta,50);
        const Word tg=h.bits(gamma+gb), tb=h.bits(beta+bb), ig=h.inv(tg), ib=h.inv(tb);
        const Word lambda=h.mul(tb,h.frob(ig));
        targets.push_back({a,ig,h.mul(h.bits(gamma*gb),ig),ib,h.mul(h.bits(beta*bb),ib),
                           lambda,h.bits(bb+h.element(lambda)*frobenius(gb,10))});
    }
    for (std::size_t i=ntarget; i<masks.size(); ++i) {
        const long degree=NumBits(masks[i])-1;
        if ((degree != 25 && degree != 50) || frobenius(roots[i],50) != roots[i]) return 1;
        const Word start = h.bits(roots[i]);
        Word u=start;
        for (long j=0; j<degree; ++j) {
            const Word square=h.mul(u,u);
            poles.push_back({conv<unsigned long>(masks[i]),u,square,h.frob(u)});
            u=square;
        }
        if (u!=start) return 1;
    }
    const Word radical=conv<unsigned long>(InvMod(to_ZZ(1023),(power2_ZZ(50)-1)/1023));
    long long norms=0, traces=0, split=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:norms,traces,split)
    for (std::size_t i=0; i<ntarget; ++i) {
        context.restore();
        const auto& t=targets[i];
        QuadraticTarget target(100);
        target.alpha=t.alpha;
        target.conjugate=frobenius(t.alpha,50);
        GF2EX x; SetX(x);
        target.quadratic=(x+target.alpha)*(x+target.conjugate);
        for (const auto& p : poles) {
            // d_s = (u^2 + Tr(s)*u + N(s))/Tr(s); Tr(1/(s+u))=1/d_s.
            const Word dg=h.mul(t.gamma_invtrace,p.square)^p.u^t.gamma_constant;
            const Word db=h.mul(t.beta_invtrace,p.square)^p.u^t.beta_constant;
            if (h.norm(dg)!=h.norm(db)) continue;
            ++norms;
            const Word k=h.mul(h.frob(dg),h.inv(db)), A=h.pow(k,radical);
            if (h.frob(A)!=h.mul(k,A)) throw std::logic_error("invalid multiplicative solution");
            const Word z=h.mul(h.mul(h.mul(A,t.beta_invtrace),h.inv(db)),
                                t.bias^p.u^h.mul(t.lambda,p.uq));
            if (z^h.frob(z)^h.frob(z,2)^h.frob(z,3)^h.frob(z,4)) continue;
            ++traces;
            const Word B=h.frob(z)^h.frob(z,3);
            if ((B^h.frob(B)) != z) throw std::logic_error("invalid additive solution");
            const Matrix m={h.element(B),h.element(A^h.mul(B,p.u)),GF2E(1),h.element(p.u)};
            GF2EX residual;
            const bool splits=target.split_residual(m,residual);
            if (IsZero(residual)) throw std::logic_error("target absent from the compact numerator");
            if (deg(GCD(residual,diff(residual))) > 0) throw std::logic_error("singular compact residual");
            if (!splits) continue;
            ++split;
            #pragma omp critical
            { std::cout << "H " << masks[i] << ' ' << p.mask << '\n'; }
        }
    }
    std::cout << "T " << ntarget << ' ' << npole << ' ' << poles.size() << ' '
              << ntarget*poles.size() << ' ' << norms << ' ' << traces << ' ' << split << '\n';
}
