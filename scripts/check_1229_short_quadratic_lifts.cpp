// Reconstruct quadratic norm polynomials and their circle components.
// Compile with C++17, -O3 -fopenmp -lntl -lgmp. The Python driver supplies input.
#include "dickson_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
constexpr int n=1229;
using Taps=std::array<int,3>;

GF2X sparse(const Taps &t) {
    GF2X f;
    for (int e:{0,t[0],t[1],t[2],n}) SetCoeff(f,e);
    return f;
}

GF2X monomial(int e,const GF2XModulus &field) {
    if (e>=0) return PowerXMod(e,field);
    GF2X x; SetX(x);
    return PowerMod(InvMod(x,field.f),-e,field);
}

GF2X minimum(const GF2X &trace,bool norm_x,const GF2XModulus &field) {
    // If Y^i=lo+hi*Y, multiplication by Y uses Y²=trace*Y+norm.
    GF2X lo,hi,next,product;
    set(lo);
    vec_GF2 sequence; sequence.SetLength(4*n);
    for (long i=0;i<4*n;++i) {
        sequence[i]=ConstTerm(lo);
        MulMod(product,hi,trace,field);
        add(next,product,lo);
        if (norm_x) MulByXMod(lo,hi,field.f); else lo=hi;
        swap(hi,next);
    }
    GF2X f=MinPolySeq(sequence,2*n);
    if (deg(f)!=2*n) throw std::runtime_error("unexpected Krylov degree");
    return f;
}

std::vector<GF2X> binomials() {
    std::vector<GF2X> powers(2*n+1);
    set(powers[0]);
    for (int i=1;i<=2*n;++i) powers[i]=powers[i-1]+(powers[i-1]<<1);
    return powers;
}

GF2X translate(const GF2X &f,const std::vector<GF2X> &powers) {
    GF2X out;
    for (long i=0;i<=deg(f);++i) if (IsOne(coeff(f,i))) out+=powers[i];
    return out;
}

struct QuadraticChart {
    int a,b;
    std::vector<std::array<GF2X,2>> terms;

    QuadraticChart(int a,int b):a(a),b(b),terms(n+1) {
        GF2X A,B;
        set(B);
        for (int e=0;e<=n;++e) {
            terms[e]={A<<(n-e),B<<(n-e)};
            GF2X next=A+B;
            if (a) next+=A<<1;
            B=A<<3;
            if (b) B+=A<<2;
            A=std::move(next);
        }
    }

    GF2X norm(const Taps &t) const {
        GF2X A,B;
        for (int e:{0,t[0],t[1],t[2],n}) {A+=terms[e][0]; B+=terms[e][1];}
        GF2X AB=A*B,As=sqr(A),u=sqr(B)+AB+(As<<3);
        if (a) u+=AB<<1;
        if (b) u+=As<<2;
        GF2X z=u>>n;
        if (deg(z)!=2*n || (z<<n)!=u || !IsOne(ConstTerm(z))) throw std::runtime_error("invalid norm polynomial");
        return z;
    }
};

ZZ mask(const GF2X &f) {
    ZZ bits;
    for (long i=0;i<=deg(f);++i) if (IsOne(coeff(f,i))) SetBit(bits,i);
    return bits;
}

int main(int argc,char **argv) {
    if (argc!=2) return 1;
    std::string mode=argv[1];
    if (mode!="orders" && mode!="monomial" && mode!="quadratic" && mode!="laurent" && mode!="witness") return 1;
    std::array<ZZ,4> primes;
    if (mode=="orders") for (auto &p:primes) if (!(std::cin>>p)) return 1;
    const ZZ Q=power2_ZZ(n)+1;
    const auto powers=binomials();
    const std::array<QuadraticChart,3> models{QuadraticChart(0,1),QuadraticChart(1,0),QuadraticChart(1,1)};
    struct Row {Taps t; int tag=0,v=0,w=0;};
    std::vector<Row> rows;
    Row row;
    while (std::cin>>row.t[0]>>row.t[1]>>row.t[2]>>row.tag) {
        if (mode=="laurent" && !(std::cin>>row.v>>row.w)) return 1;
        if (mode=="witness" && !(std::cin>>row.v)) return 1;
        rows.push_back(row);
    }
    if (!std::cin.eof()) return 1;
    std::vector<std::string> outputs(rows.size());
    #pragma omp parallel for schedule(dynamic,32)
    for (std::size_t i=0;i<rows.size();++i) {
        const Row &r=rows[i];
        std::ostringstream out;
        if (mode=="quadratic") {
            for (int m=0;m<3;++m) {
                if (m) out<<' ';
                out<<((r.tag>>m)&1 ? weight(models[m].norm(r.t)) : 0);
            }
        } else {
            GF2X f=sparse(r.t),x;
            SetX(x);
            GF2XModulus field(f);
            if (mode=="laurent") {
                GF2X L=monomial(r.tag,field);
                for (int e:{r.v,r.w}) if (e!=9999) L+=monomial(e,field);
                GF2X test=MulMod(x,InvMod(SqrMod(L,field),f),field);
                out<<(IsOne(TraceMod(test,field)) ? weight(minimum(L,true,field)) : 0);
            } else if (mode=="orders") {
                GF2X s;
                if (r.tag>0) s=monomial(r.tag,field);
                else {
                    s=monomial(3,field)+monomial(-1,field);
                    if (r.tag==-2) s+=x;
                    else if (r.tag!=-1) throw std::runtime_error("unknown quadratic chart");
                }
                if (!IsZero(dickson_1229::dickson(Q,s,field))) throw std::runtime_error("wrong circle");
                ZZ index(1);
                for (const auto &p:primes) if (IsZero(dickson_1229::dickson(Q/p,s,field))) index*=p;
                out<<index;
            } else if (mode=="witness" && r.tag<0) {
                out<<mask(models[r.tag==-1?0:2].norm(r.t));
            } else if (!IsOne(TraceMod(monomial(-r.tag,field),field))) {
                if (mode=="witness") throw std::runtime_error("reducible quadratic");
                out<<"0 0 0";
            } else {
                GF2X circle=minimum(monomial(r.tag,field),false,field);
                GF2X plus=translate(circle,powers);
                GF2X norm=minimum(monomial((r.tag+1)/2,field),true,field);
                if (mode=="witness") out<<mask(r.v==0?circle:r.v==1?plus:norm);
                else out<<weight(circle)<<' '<<weight(plus)<<' '<<weight(norm);
            }
        }
        outputs[i]=out.str();
    }
    for (const auto &s:outputs) std::cout<<s<<'\n';
}
