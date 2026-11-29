// Compare cubic split parameters using exact binary power traces and minimal polynomials.
// Build with c++ -O3 -fopenmp -std=c++17 check_1229_split_parameters.cpp -lntl -lgmp.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace NTL;
using Word = std::uint64_t;
using Taps = std::array<int,3>;
using Record = std::array<unsigned char,154>;
using Hit = std::array<long,4>;
constexpr int n=1229, width=48, limit=3*(2*width-1);

static GF2X unpack(const ZZ& z) {
    Record b;
    if (z<0 || NumBits(z)>n+1) throw std::runtime_error("invalid polynomial mask");
    BytesFromZZ(b.data(),z,b.size());
    return GF2XFromBytes(b.data(),b.size());
}
static GF2X defining(const Taps& t) {
    GF2X p;
    for (int e: {0,t[0],t[1],t[2],n}) SetCoeff(p,e);
    return p;
}

struct Target { Taps taps; int shift; };
struct Index {
    std::array<std::unordered_set<Word>,6> prefixes;
    std::unordered_map<Word,std::vector<int>> rows;
    void insert(Word key,int id) {
        for(int i=0;i<6;++i) prefixes[i].insert(key&((Word(1)<<(8*i+8))-1));
        rows[key].push_back(id);
    }
};

static std::vector<Target> read_targets(const char* path, Index& raw, Index& cubes) {
    std::ifstream input(path);
    std::vector<Target> all;
    Taps t;
    while(input>>t[0]>>t[1]>>t[2]) {
        // Newton sums from the three nonconstant, nonleading taps.
        std::array<int,limit+1> trace{};
        trace[0]=1;
        for(int j=1;j<=limit;++j) {
            for(int e:t) {
                int k=n-e;
                if(k<j) trace[j]^=trace[j-k];
                if(k==j) trace[j]^=j&1;
            }
        }
        const int c=1^trace[3];
        Word linear=0,cubic=0;
        for(int j=0;j<width;++j) {
            int odd=2*j+1, m=3*odd, bit=trace[m];
            if(c) {
                // (r+1)^m contains precisely the exponents indexed by submasks of m.
                bit=trace[0];
                for(int i=m;i;i=(i-1)&m) bit^=trace[i];
            }
            linear|=Word(trace[odd])<<j;
            cubic|=Word(bit)<<j;
        }
        raw.insert(linear,all.size());
        cubes.insert(cubic,all.size());
        all.push_back({t,c});
    }
    if(!input.eof() || all.size()!=639166) throw std::runtime_error("incomplete sparse targets");
    return all;
}

struct Comparison {
    const GF2XModulus field;
    const GF2X modulus;
    const vec_GF2 traces;

    explicit Comparison(const GF2X& f):field(f),modulus(f),traces(TraceVec(f)) {}

    void match(const GF2X& value,const Index& index,const std::vector<Target>& targets,
               long source,int map,int shift,std::vector<Hit>& hits) const {
        auto term=value, step=SqrMod(value,field);
        Word key=0;
        for(int j=0;j<width;++j) {
            Word parity=0;
            for(long k=0;k<term.xrep.length();++k) parity^=term.xrep[k]&traces.rep[k];
            key|=Word(__builtin_parityll(parity))<<j;
            if(j%8==7 && !index.prefixes[j/8].count(key)) return;
            if(j+1<width) MulMod(term,term,step,field);
        }
        GF2X m,m1;
        if(map==6) {
            static const ZZ inverse_three=(2*power2_ZZ(n)-1)/3;
            auto s=PowerMod(value,inverse_three,field);
            if(MulMod(SqrMod(s,field),s,field)!=value) throw std::runtime_error("wrong cube root");
            MinPolyMod(m,s,field,n);
            MinPolyMod(m1,s+1,field,n);
        } else MinPolyMod(m,value,field,n);
        for(int i:index.rows.at(key)) {
            const auto& target=targets[i];
            if(defining(target.taps)==(map==6 && target.shift ? m1 : m))
                hits.push_back({source,map,shift,i});
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=4) return 1;
    Index raw,cubes;
    const auto targets=read_targets(argv[1],raw,cubes);
    std::ifstream file(argv[2],std::ios::binary|std::ios::ate);
    auto bytes=file.tellg();
    if(bytes<0 || long(bytes)%154) throw std::runtime_error("invalid reference file");
    std::vector<Record> references(long(bytes)/154);
    file.seekg(0);
    if(!file.read(reinterpret_cast<char*>(references.data()),bytes)) throw std::runtime_error("unreadable references");
    const long start=std::stol(argv[3]);
    if(start<0 || start>long(references.size())) throw std::runtime_error("invalid reference range");
    ZZ modulus,point;
    if(!(std::cin>>modulus)) return 1;
    Comparison test(unpack(modulus));
    GF2E::init(test.modulus);
    int id;
    while(std::cin>>id>>point) {
        const auto& target=targets.at(id);
        const GF2X r=unpack(point);
        if(!IsZero(CompMod(defining(target.taps),r,test.field))) throw std::runtime_error("wrong control root");
        GF2EX f;
        SetCoeff(f,0,1); SetCoeff(f,1,to_GF2E(r+target.shift)); SetCoeff(f,3,1);
        vec_GF2E roots;
        FindRoots(roots,f);
        if(roots.length()!=3) throw std::runtime_error("incomplete planted fibre");
        for(const GF2E& u: {roots[0],roots[0]/roots[1]}) {
            Record b;
            BytesFromGF2X(b.data(),rep(u),b.size());
            references.push_back(b);
        }
    }
    std::vector<Hit> hits;
    #pragma omp parallel
    {
        std::vector<Hit> local;
        #pragma omp for schedule(dynamic,32)
        for(long i=0;i<long(references.size());++i) {
            const auto& b=references[i];
            const GF2X u=GF2XFromBytes(b.data(),b.size());
            if(IsZero(u)||IsOne(u)) continue;
            const GF2X v=SqrMod(u,test.field)+u, inv=InvMod(v,test.modulus);
            test.match(v+1+inv+SqrMod(inv,test.field),cubes,targets,i,6,0,local);
            if(i<start) continue;
            const GF2X iu=InvMod(u,test.modulus), iw=iu+inv;
            const std::array<GF2X,6> orbit{u,iu,u+1,iw,iu+1,iw+1};
            for(int k=0;k<6;++k) {
                auto y=SqrMod(orbit[k],test.field)+orbit[k^1];
                test.match(y,raw,targets,i,k,0,local);
                test.match(y+1,raw,targets,i,k,1,local);
            }
        }
        #pragma omp critical
        hits.insert(hits.end(),local.begin(),local.end());
    }
    std::sort(hits.begin(),hits.end());
    for(auto& h:hits) std::cout<<h[0]<<' '<<h[1]<<' '<<h[2]<<' '<<h[3]<<'\n';
}
