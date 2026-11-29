// Compile with c++ -O3 -std=c++17 check_1229_q256_affine_sources.cpp -lntl -lgmp.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using namespace NTL;

GF2X binary(const ZZ& mask) {
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(),mask,bytes.size());
    return GF2XFromBytes(bytes.data(),bytes.size());
}

GF2E frobenius(GF2E value, long steps) {
    for (long i=0; i<steps; ++i) sqr(value,value);
    return value;
}

uint64_t coefficient_mask(const GF2X& poly) {
    uint64_t mask=0;
    for (long i=0; i<=deg(poly); ++i)
        if (IsOne(coeff(poly,i))) mask|=uint64_t(1)<<i;
    return mask;
}

struct Row { uint64_t target; long scale; };

int main() {
    ZZ model;
    if (!(std::cin>>model)) throw std::invalid_argument("missing degree-1229 field modulus");
    const GF2X modulus=binary(model);
    if (deg(modulus)!=1229 || !IterIrredTest(modulus)) throw std::invalid_argument("invalid model");
    const GF2XModulus field(modulus);
    const GF2X x(1,1), y=PowerXMod(ZZ(256),field);
    if (!IsZero(PowerMod(y,6,field)+PowerMod(y,5,field)+SqrMod(y,field)+y+1+MulMod(x,SqrMod(y,field),field)))
        throw std::invalid_argument("incorrect field coordinate");
    std::vector<Row> rows;
    std::set<uint64_t> trapped,other;
    uint64_t target;
    long scale;
    while (std::cin>>target>>scale) {
        if ((target>>32)!=1 || scale<=0 || !trapped.insert(target).second)
            throw std::invalid_argument("invalid mask or duplicate input");
        rows.push_back({target,scale});
    }
    if (!std::cin.eof() || rows.size()!=2080) throw std::invalid_argument("incomplete affine pencil list");
    const GF2X coordinate=PowerXMod(ZZ(2*256*32),field);
    for (const auto& row:rows) {
        const GF2X p=binary(ZZ(row.target));
        if (!IterIrredTest(p)) throw std::invalid_argument("reducible input");
        const GF2XModulus ambient(p);
        GF2E::init(p);
        const GF2E z=to_GF2E(x), a=to_GF2E(binary(ZZ(row.scale))), b=power(a,255);
        const GF2E r=(power(z,6)+power(z,5)+sqr(z)+z+1)/sqr(z);
        if (r!=frobenius(r,16)) throw std::invalid_argument("input has no half-field image");
        const GF2E d=z+b*frobenius(z,8);
        GF2EX t; SetX(t);
        GF2EX compact=power(t,6)+power(t,5)+b*power(t,3)+(1+d)*sqr(t)+t+1;
        if (!IsOne(GCD(compact,diff(compact)))) throw std::invalid_argument("repeated compact root");
        GF2EX pow_t=t;
        const GF2EXModulus compact_mod(compact);
        for (int j=0; j<32; ++j) SqrMod(pow_t,pow_t,compact_mod);
        if (pow_t!=t) throw std::invalid_argument("compact sextic does not split");
        const auto roots=FindRoots(compact);
        if (roots.length()!=6) throw std::invalid_argument("wrong compact root count");

        GF2E generator;
        for (long i=2; IsZero(generator); ++i) {
            const GF2E u=power(to_GF2E(binary(ZZ(i))),16843009);
            if (u!=frobenius(u,4)) generator=u;
        }
        std::array<GF2E,256> constants;
        GF2E v=to_GF2E(1);
        for (int j=0; j<8; ++j,v*=generator)
            for (int i=0; i<(1<<j); ++i) constants[(1<<j)+i]=constants[i]+v;

        GF2X src(0,1),dst(0,1);
        long occurrences=0;
        auto accumulate=[&](const GF2E& point,GF2X& product,bool on_source) {
            const GF2X h=MinPolyMod(rep(point),ambient,32);
            const int degree=deg(h);
            if (degree<=0 || 32%degree) throw std::invalid_argument("invalid point norm");
            const auto mask=coefficient_mask(h);
            if (trapped.count(mask)) {
                if (!on_source || row.target!=mask) throw std::invalid_argument("additional trapped label");
                ++occurrences;
            } else {
                other.insert(mask);
            }
            MulMod(product,product,PowerMod(h,32/degree,field),field);
        };
        const GF2E inverse=inv(a);
        for (const auto& u:constants) {
            const GF2E point=z+inverse*u;
            if (!IsZero(b*frobenius(point,8)+point+d)) throw std::invalid_argument("incorrect source");
            accumulate(point,src,true);
        }
        for (const auto& point:roots) accumulate(point,dst,false);
        if (occurrences!=1 || PowerMod(dst,256,field)!=MulMod(coordinate,src,field))
            throw std::invalid_argument("target coefficient or degree-1229 identity failed");
    }
    std::cout<<rows.size()<<" "<<other.size()<<"\n";
}
