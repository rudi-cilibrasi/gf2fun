#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using NTL::GF2X;
constexpr int n = 1229;
using Triple = std::array<GF2X,3>;
using Taps = std::array<int,3>;

// U^3 = c U + (W+1). The e-th entry represents W^e U^(n-e).
std::vector<Triple> terms(int c) {
    std::vector<Triple> table(n+1);
    NTL::SetCoeff(table[n][0],0);
    for (int e=n;e>0;--e) {
        const auto &old=table[e];
        table[e-1]={old[2]+(old[2]<<1),c ? old[0]+old[2] : old[0],old[1]};
    }
    for(int e=1;e<=n;++e) for(auto &v:table[e]) v <<= e;
    return table;
}

GF2X norm(const Triple &coeff,int c) {
    const auto &[A,B,C]=coeff;
    GF2X a2=NTL::sqr(A),b2=NTL::sqr(B),c2=NTL::sqr(C);
    GF2X constant=A*(c ? a2+c2+b2 : a2);
    GF2X linear=B*(A*C+b2+(c ? c2 : GF2X()));
    GF2X quadratic=C*c2;
    return constant+linear+(linear<<1)+quadratic+(quadratic<<2);
}

// Coefficients indexed by supersets of a binary index contribute to it
// under Taylor shift by one, since binomial(i,j) is odd iff (j & i)==j.
int translated_weight(const GF2X &f) {
    std::array<uint64_t,64> bits{};
    const uint64_t masks[]={0x5555555555555555ull,0x3333333333333333ull,
        0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,
        0x0000ffff0000ffffull,0x00000000ffffffffull};
    for(long j=0;j<f.xrep.length();++j) bits[j]=f.xrep[j];
    for(auto &word:bits) for(int j=0;j<6;++j) word^=(word>>(1<<j))&masks[j];
    for(int step=1;step<64;step*=2) for(int i=0;i<64;i+=2*step)
        for(int j=i;j<i+step;++j) bits[j]^=bits[j+step];
    int sum=0;
    for(auto w:bits) sum+=__builtin_popcountll(w);
    return sum;
}

// Independent order tests in the U-polynomial basis. The small factors
// travel on stdin and are proved prime by the Python driver.
int component_tests() {
    const NTL::ZZ q=NTL::power2_ZZ(n), field=q-1, relative=q*q+q+1;
    std::array<std::vector<NTL::ZZ>,2> primes;
    for (auto &list:primes) {
        int count;
        if (!(std::cin>>count) || count<=0 || count>100) return 1;
        list.resize(count);
        for(auto &p:list) if(!(std::cin>>p) || p<=1) return 1;
    }
    int c; Taps taps;
    while(std::cin>>c>>taps[0]>>taps[1]>>taps[2]) {
        GF2X u,A,f;
        SetX(u); SetCoeff(A,3); SetCoeff(A,0);
        if(c) SetCoeff(A,1);
        for(int e:{0,taps[0],taps[1],taps[2],n}) f+=power(A,e)<<(n-e);
        NTL::GF2XModulus mod(f);
        GF2X r=MulMod(A,InvMod(u,f),mod);
        for(int side=0;side<2;++side) {
            const auto &z=side ? u : r;
            const auto &order=side ? relative : field;
            NTL::ZZ known(1);
            if(!IsOne(PowerMod(z,order,mod))) return 1;
            for(const auto &p:primes[side]) {
                if(order%p!=0 || IsOne(PowerMod(z,order/p,mod))) return 1;
                known*=p;
            }
            if(IsOne(PowerMod(z,known,mod))) return 1;
        }
        std::cout<<c<<' '<<taps[0]<<' '<<taps[1]<<' '<<taps[2]<<'\n';
    }
    return std::cin.eof()?0:1;
}

int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="components") return component_tests();
    if(argc!=1) return 1;
    static_assert(NTL_BITS_PER_LONG==64,"64-bit NTL required");
    std::array<std::vector<Triple>,2> tab{terms(0),terms(1)};
    int c; Taps taps;
    while(std::cin>>c>>taps[0]>>taps[1]>>taps[2]) {
        if(!(c==0||c==1)||!(0<taps[0]&&taps[0]<taps[1]&&taps[1]<taps[2]&&taps[2]<n)) return 1;
        Triple f;
        for (int i:{0,taps[0],taps[1],taps[2],n})
            for(int j=0;j<3;++j) f[j]+=tab[c][i][j];
        GF2X F=norm(f,c);
        if(deg(F)!=3*n||!IsOne(ConstTerm(F)))throw std::runtime_error("invalid cubic norm");
        std::cout<<weight(F)<<' '<<translated_weight(F)<<' '<<translated_weight(NTL::reverse(F,3*n))<<'\n';
    }
    return std::cin.eof()?0:1;
}
