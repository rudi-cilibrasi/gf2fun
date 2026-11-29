// C++17, NTL. Use -O3 -march=native -fopenmp on a PCLMUL-capable x86 CPU.
// stdin: oriented sparse taps, one triple per line. stdout: binary component masks.
#include "sparse_modulus_1229.hpp"
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace pentanomial_1229;
using Taps = std::array<int,3>;
using NTL::GF2X;
using NTL::ZZ;

static GF2X polynomial(const Element& x) {
    std::array<unsigned char,8*words> bytes;
    for (int i=0; i<words; ++i)
        for (int j=0;j<8;++j) bytes[8*i+j] = x[i]>>(8*j);
    return NTL::GF2XFromBytes(bytes.data(),bytes.size());
}
static Element packed(const GF2X& x) {
    std::array<unsigned char,8*words> bytes;
    NTL::BytesFromGF2X(bytes.data(),x,bytes.size());
    Element v{};
    for (int i=0;i<words;++i)
        for (int j=0;j<8;++j) v[i] |= Word(bytes[8*i+j])<<(8*j);
    return v;
}
#if defined(__PCLMUL__)
template<int n>
static inline void product(Word* c,const Word* a,const Word* b) {
    if constexpr(n==5) {
        __m128i sums[9]{};
        for (int i=0;i<5;++i)
            for (int j=0;j<5;++j)
                sums[i+j] ^= _mm_clmulepi64_si128(_mm_cvtsi64_si128(a[i]),
                                                   _mm_cvtsi64_si128(b[j]),0);
        __m128i carry{};
        for (int i=0;i<9;++i) {
            c[i] = _mm_cvtsi128_si64(sums[i]^carry);
            carry = _mm_srli_si128(sums[i],8);
        }
        c[9] = _mm_cvtsi128_si64(carry);
    } else {
        constexpr int m=n/2;
        Word aa[m],bb[m],middle[n];
        for (int i=0;i<m;++i) { aa[i]=a[i]^a[m+i]; bb[i]=b[i]^b[m+i]; }
        product<m>(c,a,b);
        product<m>(c+n,a+m,b+m);
        product<m>(middle,aa,bb);
        for (int i=0;i<n;++i) middle[i]^=c[i]^c[n+i];
        for (int i=0;i<n;++i) c[m+i]^=middle[i];
    }
}
#endif
static WideElement multiply(const Element& a,const Element& b) {
    WideElement c{};
#if defined(__PCLMUL__)
    static_assert(words==20);
    product<20>(c.data(),a.data(),b.data());
#else
    const GF2X p=polynomial(a)*polynomial(b);
    for (long i=0;i<=deg(p);++i) if (IsOne(coeff(p,i))) c[i/64]|=Word(1)<<(i%64);
#endif
    return c;
}

struct Field {
    SparseModulus sparse;
    Element tail{1};
    bool shift;
    explicit Field(const Taps& t): sparse(t[0],t[1],t[2]) {
        for (int i:t) tail[i/64]|=Word(1)<<(i%64);
        auto has=[&](int e){return std::find(t.begin(),t.end(),e)!=t.end();};
        shift=(has(degree-1) && !has(degree-2)) ^ has(degree-3);
    }
    Element by_abscissa(const Element& v) const {
        Element w;
        const Word feedback=-(v.back()>>(top_bits-1));
        Word carry=0;
        for (int i=0;i<words;++i) {
            w[i]=(v[i]<<1)^carry^(feedback&tail[i]);
            if (shift) w[i]^=v[i];
            carry=v[i]>>63;
        }
        w.back()&=(Word(1)<<top_bits)-1;
        return w;
    }
    Element affine(const Element& x,const Element& z) const {
        GF2X m=polynomial(tail);
        SetCoeff(m,degree);
        return packed(MulMod(polynomial(x),InvMod(polynomial(z),m),m));
    }
};

struct Projective { Element x,z; };
using Bits=std::vector<bool>;

template<bool original>
static Projective ladder(const Field& f,const Element& base,const Bits& bits) {
    Projective lo{base,{1}},hi=lo;
    auto fourth=[&](Element& t){f.sparse.square(t); f.sparse.square(t);};
    fourth(hi.x);
    for (bool bit:bits) {
        // The fixed difference has affine x-coordinate base. Its neighbours
        // satisfy x(P+Q) + x(P-Q) = 1/(x(P)+x(Q))^2.
        auto cross=multiply(lo.x,hi.z);
        auto other=multiply(lo.z,hi.x);
        for (int j=0;j<2*words;++j) cross[j]^=other[j];
        auto denominators=multiply(lo.z,hi.z);
        Element z=f.sparse.reduce(cross), x=f.sparse.reduce(denominators);
        f.sparse.square(z); f.sparse.square(x);
        Element fixed;
        if constexpr(original) fixed=f.by_abscissa(z);
        else {
            auto raw=multiply(base,z);
            fixed=f.sparse.reduce(raw);
        }
        for (int j=0;j<words;++j) x[j]^=fixed[j];
        Projective& doubled=bit?hi:lo;
        Projective& sum=bit?lo:hi;
        fourth(doubled.x); fourth(doubled.z);
        sum={x,z};
    }
    if (lo.x==Element{} && lo.z==Element{}) throw std::runtime_error("invalid projective abscissa");
    return lo;
}

static unsigned char classify(const Taps& t,const std::array<Bits,4>& scalars) {
    Field f(t);
    Element base{2+Word(f.shift)};
    unsigned char mask=0;
    auto shared=ladder<true>(f,base,scalars[0]); // [3B]P
    if (shared.z!=Element{}) {
        const Element c=f.affine(shared.x,shared.z);
        if (ladder<false>(f,c,scalars[1]).z!=Element{}) mask|=1; // [3BA]P
        if (ladder<false>(f,c,scalars[2]).z!=Element{}) mask|=2; // [3B*2459]P
    }
    if (ladder<true>(f,base,scalars[3]).z!=Element{}) mask|=4;  // [3*2459*A]P
    return mask;
}

int main() {
    const ZZ Q=NTL::power2_ZZ(degree)+1, A=NTL::conv<ZZ>("14921458432448378147396639454902301142300229903851");
    const ZZ B=Q/(3*2459*A);
    if (3*2459*A*B!=Q) throw std::runtime_error("incorrect group order");
    std::array<ZZ,4> integers{3*B,A,ZZ(2459),Q/B};
    std::array<Bits,4> scalars;
    for (int i=0;i<4;++i)
        for (int j=NumBits(integers[i])-2;j>=0;--j) scalars[i].push_back(bit(integers[i],j));
    std::vector<Taps> taps;
    Taps row{};
    while (std::cin>>row[0]>>row[1]>>row[2]) {
        if (!(0<row[0] && row[0]<row[1] && row[1]<row[2] && row[2]<degree))
            throw std::runtime_error("invalid support");
        taps.push_back(row);
    }
    if (!std::cin.eof()) throw std::runtime_error("unfinished support");
    std::vector<unsigned char> out(taps.size());
    #pragma omp parallel for schedule(dynamic,16)
    for (size_t i=0;i<taps.size();++i) out[i]=classify(taps[i],scalars);
    std::cout.write(reinterpret_cast<const char*>(out.data()),out.size());
}
