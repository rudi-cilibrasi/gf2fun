// Build with g++ -O3 -std=c++17 -fopenmp SOURCE -lntl -lgmp -o LINES.
#include <NTL/GF2XFactoring.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
constexpr unsigned cardinality = 8192;
constexpr long degree = 1781;
constexpr long width = (degree + 7) / 8;

std::string bytes(const GF2X& v) {
    std::string out(width, '\0');
    BytesFromGF2X(reinterpret_cast<unsigned char*>(out.data()), v, width);
    return out;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("supply an output path");
    GF2X f;
    for (long e : {0, 446, 669, 889, 1781}) SetCoeff(f, e);
    if (!IterIrredTest(f)) throw std::runtime_error("the pentanomial is reducible");
    const GF2XModulus field(f);
    const ZZ G = power2_ZZ(degree) - 1, B = power2_ZZ(137) - 1;
    const ZZ p = to_ZZ("32032215596496435569"), q = to_ZZ("5439042183600204290159");
    if (p*q != B) throw std::runtime_error("incorrect subfield order");
    GF2X x; SetX(x);
    const GF2X u = PowerXMod(G / (cardinality - 1), field);
    std::array<GF2X, 13> basis;
    set(basis[0]);
    for (unsigned j=1; j<basis.size(); ++j) basis[j] = MulMod(basis[j-1], u, field);
    std::vector<GF2X> constants(cardinality), frobenius(degree);
    std::map<std::string, unsigned> codes;
    for (unsigned a=0; a<cardinality; ++a) {
        if (a) constants[a] = constants[a & (a-1)] + basis[__builtin_ctz(a)];
        if (!codes.emplace(bytes(constants[a]),a).second) throw std::runtime_error("bad subfield basis");
    }
    std::vector<unsigned> logs(cardinality), powers(cardinality-1);
    GF2X v(0,1);
    for (unsigned j=0; j<powers.size(); ++j) {
        unsigned a=codes.at(bytes(v));
        if (!a || (j && a==1)) throw std::runtime_error("short subfield generator orbit");
        powers[j]=a; logs[a]=j;
        v=MulMod(v,u,field);
    }
    if (!IsOne(v)) throw std::runtime_error("bad subfield generator");
    auto twist = [&](unsigned a, unsigned i) {
        return a ? powers[(logs[a] * (1u << (i%13))) % (cardinality-1)] : 0u;
    };
    frobenius[0]=x;
    for (long i=1;i<degree;++i) frobenius[i]=SqrMod(frobenius[i-1],field);
    std::vector<std::string> rows(cardinality);
    #pragma omp parallel for schedule(static)
    for (unsigned a=0;a<cardinality;++a) {
        GF2X norm13(0,1), norm137(0,1);
        for (unsigned j=0;j<137;++j)
            norm13=MulMod(norm13, frobenius[13*j]+constants[a],field);
        for (unsigned j=0;j<13;++j)
            norm137=MulMod(norm137, frobenius[137*j]+constants[twist(a,137*j)],field);
        GF2X top=MulMod(frobenius[150]+constants[twist(a,150)], x+constants[a],field);
        GF2X bottom=MulMod(frobenius[137]+constants[twist(a,137)],frobenius[13]+constants[a],field);
        GF2X big=MulMod(top,InvMod(bottom,f),field);
        auto value=codes.at(bytes(norm13));
        if (!value) std::abort();
        rows[a].push_back(char(value));
        rows[a].push_back(char(value>>8));
        GF2X small_p = PowerMod(norm137, B/p, field);
        GF2X small_q = PowerMod(norm137, B/q, field);
        rows[a]+=bytes(small_p);
        rows[a]+=bytes(small_q);
        rows[a]+=bytes(big);
        if (a < 2 || a == 0x1eb9 || a % 509 == 0) {
            const GF2X y = x + constants[a];
            if (PowerMod(y,G/(cardinality-1),field) != norm13 ||
                PowerMod(y,G/p,field) != small_p || PowerMod(y,G/q,field) != small_q ||
                PowerMod(y,B*(cardinality-1),field) != big) std::abort();
        }
    }
    std::ofstream out(argv[1],std::ios::binary);
    if (!out) throw std::runtime_error("cannot write projections");
    for (const auto& row:rows) out.write(row.data(),row.size());
    if (!out) throw std::runtime_error("incomplete projections");
    const GF2X inv=InvMod(x,f);
    auto h=B*(cardinality-1);
    for (auto y:{x,inv}) {
        auto sigma=y;
        for (unsigned j=0;j<13;++j) sigma=SqrMod(sigma,field);
        bool outside = !IsOne(PowerMod(y+sigma,h,field));
        std::cout << (y==x ? "root" : "inverse") << " difference outside the product subgroup: " << outside << "\n";
        if (!outside) throw std::runtime_error("unexpected product-subgroup intersection");
    }
    std::cout<<"subfield modulus "<<MinPolyMod(u,field,13)<<"\n";
    return 0;
}
