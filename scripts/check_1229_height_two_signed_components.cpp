// Compare every signed large-prime projection in one or more coordinate banks.
// Build with C++17, NTL, GMP, -O3 -march=native -fopenmp.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace NTL;

namespace {
using Coordinate=std::array<unsigned char,160>;
struct Entry {
    std::array<unsigned char,16> tag;
    int32_t label;
};
void compare(int argc,char** argv) {
    ZZ modulus;
    std::array<ZZ,4> p;
    if (!(std::cin>>modulus>>p[0]>>p[1]>>p[2]>>p[3])) throw std::runtime_error("missing group data");
    Coordinate field_bytes;
    BytesFromZZ(field_bytes.data(),modulus,field_bytes.size());
    GF2XModulus field(GF2XFromBytes(field_bytes.data(),field_bytes.size()));
    const ZZ group=power2_ZZ(1229)-1;
    if (deg(field)!=1229 || p[2]*p[3]<=1 || group%(p[2]*p[3])!=0)
        throw std::runtime_error("invalid projected group");
    std::vector<Coordinate> input;
    for (int i=1;i<argc;++i) {
        std::ifstream stream(argv[i],std::ios::binary|std::ios::ate);
        auto size=stream.tellg();
        if (size<=0 || size%sizeof(Coordinate)!=0) throw std::runtime_error("invalid coordinate bank");
        auto first=input.size();
        input.resize(first+size/sizeof(Coordinate));
        stream.seekg(0);
        stream.read(reinterpret_cast<char*>(input.data()+first),size);
        if (!stream) throw std::runtime_error("short coordinate file");
    }
    if (input.size()>=INT32_MAX) throw std::runtime_error("too many inputs");
    const ZZ power=group/(p[2]*p[3]);
    auto original=[&](size_t i) {return GF2XFromBytes(input[i].data(),input[i].size());};
    std::array<std::vector<Entry>,2> tables;
    for (auto &tab:tables) tab.resize(2*input.size()+1);
    const GF2X one(1);
    for (auto &tab:tables) BytesFromGF2X(tab.back().tag.data(),one,16);
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i=0;i<input.size();++i) {
        const auto combined=PowerMod(original(i),power,field);
        for (size_t j=0;j<2;++j) {
            const auto value=PowerMod(combined,p[3-j],field);
            for (int sign=0;sign<2;++sign) {
                auto &entry=tables[j][2*i+sign];
                entry.label=(sign ? -1:1)*static_cast<int32_t>(i+1);
                BytesFromGF2X(entry.tag.data(),sign ? InvMod(value,field):value,entry.tag.size());
            }
        }
    }
    for (size_t j=0;j<2;++j) {
        auto &tab=tables[j];
        std::sort(tab.begin(),tab.end(),[](const Entry &a,const Entry &b){return a.tag<b.tag;});
        auto exact=[&](int32_t label) {
            if (!label) return one;
            auto value=PowerMod(original(std::abs(label)-1),group/p[j+2],field);
            return label<0 ? InvMod(value,field):value;
        };
        uint64_t collisions=0;
        for (size_t i=1;i<tab.size();++i)
            for (size_t k=i;k>0 && tab[k-1].tag==tab[i].tag;--k)
                if (exact(tab[i].label)==exact(tab[k-1].label)) {
                    ++collisions;
                    std::cout<<"equal "<<p[j+2]<<' '<<tab[k-1].label<<' '<<tab[i].label<<'\n';
                }
        std::cout<<"prime "<<p[j+2]<<" signed rows "<<tab.size()<<" equal pairs "<<collisions<<std::endl;
    }
}
}
int main(int argc,char** argv) {
    if (argc<2) throw std::invalid_argument("expected original-field coordinate banks");
    compare(argc,argv);
}
