// Enumerate Hermitian sublines in the binary q=256 model.
// c++ -std=c++17 -O3 -fopenmp scripts/check_1229_q256_hermitian.cpp -lntl -lgmp
#include <NTL/GF2EXFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <vector>
using namespace NTL;
using U=uint64_t;

GF2X binary(int m) {
    GF2X f;
    for(int i=0;i<=16;i++) if(m>>i&1) SetCoeff(f,i);
    return f;
}
int bits(const GF2E& x) {
    int m=0;
    for(int i=0;i<16;i++) if(IsOne(coeff(rep(x),i))) m|=1<<i;
    return m;
}
U label(GF2EX f) {
    auto product=f;
    for(int k=1;k<16;k++) {
        for(int r=0;r<2;r++) SetCoeff(f,r,sqr(coeff(f,r)));
        product*=f;
    }
    U mask=0;
    for(int k=0;k<=32;k++) {
        if(IsOne(coeff(product,k))) mask|=U(1)<<k;
        else if(!IsZero(coeff(product,k))) throw std::runtime_error("nonbinary norm");
    }
    return mask;
}

int main() {
    GF2E::init(binary(0x1002d));
    GF2EContext field;
    field.save();
    std::vector<int> sub;
    std::vector<std::array<int,3>> inputs;
    std::vector<int> conjugate(65536),square(65536);
    for(int a=0;a<65536;a++) {
        auto x=to_GF2E(binary(a));
        for(int i=1;i<=8;i++) {
            x=sqr(x);
            if(i==1) square[a]=bits(x);
        }
        conjugate[a]=bits(x);
        if(conjugate[a]==a) sub.push_back(a);
    }
    if(sub.size()!=256) return 1;
    // A=1: centers and constants. A=0: normalize d to 1, or b to norm 1.
    for(int b=0;b<65536;b++) {
        int j=square[b],period=1;
        while(j>b) {j=square[j];++period;}
        if(j!=b) continue;
        int norm=bits(to_GF2E(binary(b))*to_GF2E(binary(conjugate[b])));
        for(int d:sub) if(d!=norm) {
            int m=d; bool keep=true;
            for(int k=1;k<16;k++) {
                m=square[m];
                if(k%period==0 && m<d) {keep=false; break;}
            }
            if(keep) inputs.push_back({1,b,d});
        }
        if(b) inputs.push_back({0,b,1});
        if(norm==1) inputs.push_back({0,b,0});
    }
    std::cerr<<"subline orbits "<<inputs.size()<<"\n";
    std::vector<std::string> out(inputs.size());
    #pragma omp parallel for schedule(dynamic,128)
    for(size_t i=0;i<inputs.size();i++) {
        field.restore();
        auto [a,b,d]=inputs[i];
        GF2EX t;
        SetX(t);
        auto h=power(t,6)+power(t,5)+sqr(t)+t+1;
        GF2EX f=(a*t+to_GF2E(binary(conjugate[b])))*h+
                (to_GF2E(binary(b))*t+to_GF2E(binary(d)))*sqr(t);
        MakeMonic(f);
        GF2EX x=t;
        GF2EXModulus mod(f);
        for(int k=0;k<32;k++) SqrMod(x,x,mod);
        if(x!=t) continue;
        vec_pair_GF2EX_long fac;
        CanZass(fac,f);
        std::vector<U> targets;
        for(long j=0;j<fac.length();j++) if(deg(fac[j].a)==2)
            targets.push_back(label(fac[j].a));
        if(targets.empty()) continue;
        std::sort(targets.begin(),targets.end());
        std::ostringstream line;
        line<<a<<" "<<b<<" "<<d;
        for(auto h:targets) line<<" "<<h;
        line<<"\n";
        out[i]=line.str();
    }
    for(const auto& s:out) std::cout<<s;
}
