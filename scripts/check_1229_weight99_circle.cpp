// C++17 with -fopenmp -lntl -lgmp. Input is supplied by the Python verifier.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
constexpr long n = 1229;
using Primes = std::array<ZZ,4>;

void require(bool condition, const char *reason) {
    if (!condition) throw std::runtime_error(reason);
}

GF2X polynomial(const ZZ &mask) {
    GF2X f;
    for (long i=0;i<NumBits(mask);++i) if (bit(mask,i)) SetCoeff(f,i);
    return f;
}

GF2X dickson(const ZZ &exponent, const GF2X &trace, const GF2XModulus &field) {
    GF2X current, next=trace;
    for (long i=NumBits(exponent)-1;i>=0;--i) {
        GF2X odd=MulMod(current,next,field)+trace;
        if (bit(exponent,i)) {
            next=SqrMod(next,field);
            current=std::move(odd);
        } else {
            current=SqrMod(current,field);
            next=std::move(odd);
        }
    }
    return current;
}

int main(int argc,char **argv) {
    const ZZ q=power2_ZZ(n), Q=q+1;
    Primes primes;
    for (auto &p:primes) if (!(std::cin>>p)) return 1;
    if (argc==2 && std::string(argv[1])=="record") {
        ZZ trace_mask,cubic_mask;
        if (!(std::cin>>trace_mask>>cubic_mask)) return 1;
        GF2X base=polynomial(trace_mask), sextic, cubic=polynomial(cubic_mask);
        for (long j=0;j<=deg(base);++j) if (IsOne(coeff(base,j))) SetCoeff(sextic,3*j);
        require(deg(base)==2*n && deg(sextic)==6*n && deg(cubic)==3*n,"wrong record degrees");
        require(weight(base)==81 && weight(sextic)==81 && weight(cubic)==99,"wrong record weights");
        require(IterIrredTest(base) && IterIrredTest(sextic),"reducible circle polynomial");
        GF2XModulus F(sextic);
        GF2X w; SetX(w);
        const auto z=w+InvMod(w,sextic);
        require(IsZero(CompMod(cubic,z,F)),"wrong trace down to the weight-99 input");
        require(IsOne(PowerXMod(3*Q,F)),"incorrect sextic order");
        for (const auto &p:primes) require(!IsOne(PowerXMod(3*Q/p,F)),"deficient sextic order");
        require(PowerMod(w+1,q*q*q+1,F)==z,"wrong norm of the sextic translate");
        std::cout<<"verified record\n";
        return 0;
    }
    if (argc!=1) return 1;
    std::vector<std::array<int,3>> rows;
    int a,b,c;
    while (std::cin>>a>>b>>c) rows.push_back({a,b,c});
    if (!std::cin.eof()) return 1;
    std::vector<int> codes(rows.size());
    #pragma omp parallel for schedule(dynamic,8)
    for (std::size_t j=0;j<rows.size();++j) {
        GF2X f,t;
        for (int i:{0,rows[j][0],rows[j][1],rows[j][2],int(n)}) SetCoeff(f,i);
        SetCoeff(t,3); // beta^3 in the supplied beta-polynomial basis
        GF2XModulus field(f);
        require(IsZero(dickson(Q,t,field)),"trace does not come from the circle");
        int code=0;
        for (int i=0;i<4;++i) if (IsZero(dickson(Q/primes[i],t,field))) code|=1<<i;
        codes[j]=code;
    }
    for (int code:codes) std::cout<<code<<'\n';
}
