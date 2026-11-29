// Cubic splitting for both orientations of each irreducible pentanomial.
#include "sparse_modulus_1229.hpp"
#include <algorithm>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using namespace pentanomial_1229;
using Taps = std::array<int,3>;

// In H[U]/(U^3+(r+1+translate)U+1), the powers U^(2^i)
// have the form bU+dU^2. Frobenius sends (b,d) to (d^2,b^2+(r+1+translate)d^2).
unsigned chart(const Taps &taps) {
    const auto has = [&](int e) {return std::find(taps.begin(),taps.end(),e) != taps.end();};
    bool translate = (has(degree-1) && !has(degree-2)) ^ has(degree-3);
    SparseModulus f(taps[0],taps[1],taps[2]);
    Element b{1},d{};
    for(int j=0;j<degree;++j) {
        f.square(b);
        f.square(d);
        Element next{};
        Word carry=0;
        for(int i=0;i<words;++i) {
            next[i]=b[i]^(d[i]<<1)^carry;
            if(!translate)next[i]^=d[i];
            carry=d[i]>>63;
        }
        if((next.back()>>top_bits)&1) {
            next[0]^=1;
            for(int e:taps)next[e/64]^=Word(1)<<(e%64);
            next.back()^=Word(1)<<top_bits;
        }
        b=d;d=next;
    }
    bool split=b==Element{1} && d==Element{};
    return unsigned(translate)*2+unsigned(!split);
}
int main(){
    std::vector<Taps> all; std::string line;
    while(std::getline(std::cin,line)) {
        Taps t;
        if(line=="a,b,c,missing_mask")continue;
        if (std::sscanf(line.c_str(),"%d,%d,%d",&t[0],&t[1],&t[2]) != 3 ||
            !(0 < t[0] && t[0] < t[1] && t[1] < t[2] && t[2] < degree)) return 1;
        all.push_back(t);
    }
    std::vector<unsigned> out(all.size());
    #pragma omp parallel for schedule(dynamic,64)
    for(size_t i=0;i<all.size();++i) {
        auto t=all[i];
        Taps rev{degree-t[2],degree-t[1],degree-t[0]};
        out[i]=chart(t)+4*chart(rev);
    }
    for(auto value:out) std::cout<<value<<'\n';
}
