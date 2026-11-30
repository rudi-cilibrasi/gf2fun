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
// z+z^{-1} has the same minimal polynomial on a complete signed
// Frobenius orbit. Conversely its two lifts satisfy X^2+(z+z^{-1})X+1.
void orbit_census(const std::vector<Coordinate>& input,const GF2XModulus& field,
                 const ZZ& group,const std::array<ZZ,4>& primes) {
    std::array<std::vector<std::pair<Coordinate,int32_t>>,2> tables;
    for (auto &table:tables) table.resize(input.size());
    const ZZ power=group/(primes[2]*primes[3]);
    bool full_degree=true;
    #pragma omp parallel for schedule(dynamic,16) reduction(&&:full_degree)
    for (size_t i=0;i<input.size();++i) {
        const auto combined=PowerMod(GF2XFromBytes(input[i].data(),input[i].size()),power,field);
        for (size_t j=0;j<2;++j) {
            auto z=PowerMod(combined,primes[3-j],field);
            auto y=z+InvMod(z,field);
            auto poly=MinPolyMod(y,field);
            full_degree=full_degree && deg(poly)==1229;
            auto &row=tables[j][i];
            BytesFromGF2X(row.first.data(),poly,row.first.size());
            row.second=i;
        }
    }
    if (!full_degree) throw std::runtime_error("short prime orbit");
    for (size_t j=0;j<2;++j) {
        auto &table=tables[j];
        std::sort(table.begin(),table.end());
        size_t maximum=0,classes=0;
        for (size_t first=0;first<table.size();) {
            size_t end=first+1;
            while (end<table.size() && table[first].first==table[end].first) ++end;
            maximum=std::max(maximum,end-first);
            ++classes;
            if (end-first>1) {
                std::cout<<"orbit "<<primes[j+2];
                for (size_t k=first;k<end;++k) std::cout<<' '<<table[k].second;
                std::cout<<'\n';
            }
            first=end;
        }
        std::cout<<"prime "<<primes[j+2]<<" classes "<<classes<<" max "<<maximum<<std::endl;
    }
}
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
    bool orbits=std::string(argv[1])=="--orbits";
    for (int i=orbits?2:1;i<argc;++i) {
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
    if (orbits) {
        orbit_census(input,field,group,p);
        return;
    }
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
