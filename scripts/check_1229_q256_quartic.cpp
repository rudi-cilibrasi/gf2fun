// Enumerate quartic pencils from the affine group of F_4.
// c++ -std=c++17 -O3 -fopenmp scripts/check_1229_q256_quartic.cpp -lntl -lgmp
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
    for(int i=0;i<=8;i++) if(m>>i&1) SetCoeff(f,i);
    return f;
}
int bits(const GF2E& x) {
    int m=0;
    for(int i=0;i<8;i++) if(IsOne(coeff(rep(x),i))) m|=1<<i;
    return m;
}
U label(GF2EX f) {
    auto product=f;
    for(int k=1;k<8;k++) {
        for(int r=0;r<4;r++) SetCoeff(f,r,sqr(coeff(f,r)));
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
    GF2E::init(binary(0x11b));
    GF2EContext field;
    field.save();
    GF2E b[256];
    int square[257];
    for(int j=0;j<256;j++) {
        b[j]=to_GF2E(binary(j));
        square[j]=bits(sqr(b[j]));
    }
    square[256]=256;
    // The pole code 256 represents infinity.
    std::vector<std::array<int,3>> inputs;
    for(int p=0;p<=256;p++) for(int a=1;a<256;a++) for(int d=0;d<256;d++) {
        std::array<int,3> v={p,a,d},w=v;
        do {for(int& t:w) t=square[t];} while(w>v);
        if(w==v) inputs.push_back(v);
    }

    if(inputs.size()!=2097648) return 1;
    std::cerr<<"orbits "<<inputs.size()<<"\n";
    std::vector<std::string> out(inputs.size());
    #pragma omp parallel for schedule(dynamic,128)
    for(size_t i=0;i<inputs.size();i++) {
        field.restore();
        auto [p,a,d]=inputs[i];
        GF2EX t;
        SetX(t);
        auto l=sqr(t),h=power(t,6)+power(t,5)+l+t+1;
        GF2EX f;
        if(p==256) f=power(l+b[a]*(h+l*t),3)+(b[d]+b[a]*t)*(b[d]*l+b[a]*h)*sqr(l);
        else {
            auto y=t+b[p],z=h+b[p]*l;
            f=power(y*z+b[a]*(z+l*y),3)+(b[d]*y+b[a])*(b[d]*z+b[a]*l)*sqr(y*z);
        }
        if(deg(f)<4) continue;
        MakeMonic(f);
        GF2EX x=t,r;
        GF2EXModulus mod(f);
        for(int k=1;k<=32;k++) {
            SqrMod(x,x,mod);
            if(k==16) r=x+t;
        }
        // Strip all factors of relative degrees one and two.
        auto g=GCD(f,x+t);
        g=g/GCD(g,r);
        if(!deg(g)) continue;
        vec_pair_GF2EX_long fac;
        CanZass(fac,g);
        std::vector<U> targets;
        for(long j=0;j<fac.length();j++) {
            if(deg(fac[j].a)!=4) throw std::runtime_error("not a quartic");
            targets.push_back(label(fac[j].a));
        }
        std::sort(targets.begin(),targets.end());
        std::ostringstream line;
        line<<p<<" "<<a<<" "<<d;
        for(auto m:targets) line<<" "<<m;
        line<<"\n";
        out[i]=line.str();
    }
    for(const auto& s:out) std::cout<<s;
}
