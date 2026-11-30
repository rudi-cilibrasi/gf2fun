// Find trinomials divisible by a sparse input using windows of a binary recurrence.
#include <NTL/GF2X.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace NTL;

namespace {
using Word=uint64_t;
using Pair=std::pair<int,int>;
constexpr int degree=1229, bound=16384;

Word mix(Word x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}

std::vector<Pair> multiples(const GF2X& f, int limit, size_t& candidates) {
    const int n=deg(f), length=limit+64;
    std::vector<unsigned char> initial((n+7)/8);
    for (size_t i=0;i<initial.size();++i)
        initial[i]=static_cast<unsigned char>(mix(UINT64_C(1738269911)+i/8)>>(8*(i%8)));
    auto numerator=trunc(GF2XFromBytes(initial.data(),initial.size()),n);
    SetCoeff(numerator,0);
    auto sequence=MulTrunc(numerator,InvTrunc(reverse(f),length),length);
    std::vector<Word> bits((length+63)/64+1);
    std::vector<unsigned char> packed((length+7)/8);
    BytesFromGF2X(packed.data(),sequence,packed.size());
    for (size_t i=0;i<packed.size();++i) bits[i/8] |= Word(packed[i]) << (8*(i%8));
    auto window=[&](int j){
        int k=j%64;
        return k ? (bits[j/64]>>k)|(bits[j/64+1]<<(64-k)) : bits[j/64];
    };
    size_t capacity=1;
    while (capacity<2u*limit) capacity*=2;
    std::vector<int> indices(capacity,-1);
    std::vector<Word> keys(limit+1);
    const Word constant=window(0);
    std::vector<Pair> matches;
    GF2XModulus field(f);
    for (int a=1;a<=limit;++a) {
        const Word value=window(a), target=value^constant;
        size_t slot=mix(target)&(capacity-1);
        while (indices[slot]!=-1) {
            const int b=indices[slot];
            if (keys[b]==target) {
                ++candidates;
                if (IsOne(PowerXMod(a,field)+PowerXMod(b,field))) matches.emplace_back(b,a);
            }
            slot=(slot+1)&(capacity-1);
        }
        slot=mix(value)&(capacity-1);
        while (indices[slot]!=-1) slot=(slot+1)&(capacity-1);
        indices[slot]=a;
        keys[a]=value;
    }
    std::sort(matches.begin(),matches.end());
    return matches;
}
}

int main(){
    GF2X small(5,1);
    SetCoeff(small,2); SetCoeff(small,0);
    const GF2XModulus test(small);
    std::vector<Pair> expected;
    for(int b=1;b<=64;++b)
        for(int a=b+1;a<=64;++a)
            if(IsOne(PowerXMod(a,test)+PowerXMod(b,test))) expected.emplace_back(b,a);
    size_t controls=0;
    if (expected.empty() || multiples(small,64,controls)!=expected)
        throw std::runtime_error("direct exhaustive trinomial control failed");
    std::vector<std::array<int,3>> supports;
    int u,v,w;
    while(std::cin>>u>>v>>w){
        if(!(0<u && u<v && v<w && w<degree)) throw std::runtime_error("invalid sparse taps");
        supports.push_back({u,v,w});
    }
    if(!std::cin.eof() || supports.size()!=319583) throw std::runtime_error("incomplete sparse census");
    size_t hits=0,candidates=0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:hits,candidates)
    for(size_t i=0;i<supports.size();++i){
        GF2X f(degree,1);
        SetCoeff(f,0);
        for(int j:supports[i]) SetCoeff(f,j);
        for(auto [b,a]:multiples(f,bound,candidates)){
            ++hits;
            #pragma omp critical
            std::cout<<"match "<<i<<' '<<b<<' '<<a<<'\n';
        }
    }
    std::cout<<"rows "<<supports.size()<<" bound "<<bound<<" candidates "<<candidates
             <<" matches "<<hits<<" controls "<<expected.size()<<'\n';
}
