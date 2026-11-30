// Verify the known primary components of the full degree-three norm census.
// Compile with C++17, OpenMP, NTL, and GMP.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using namespace NTL;
constexpr int q=1024, n=1229, entries=q*(q+1)/2;
using Coordinate=std::array<unsigned char,160>;

GF2X decode(const ZZ& mask) {
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(),mask,bytes.size());
    return GF2XFromBytes(bytes.data(),bytes.size());
}

struct Record { GF2X value; int index; };
class Dictionary {
    std::unordered_multimap<uint64_t, Record> rows;
    static uint64_t key(const GF2X& value) {
        uint64_t tag;
        BytesFromGF2X(reinterpret_cast<unsigned char*>(&tag),value,8);
        return tag;
    }
public:
    void insert(const GF2X& value,int index) { rows.emplace(key(value),Record{value,index}); }
    template<class F>
    void matches(const GF2X& value,F emit) const {
        auto range=rows.equal_range(key(value));
        for (auto it=range.first; it!=range.second; ++it)
            if (it->second.value==value) emit(it->second.index);
    }
    int logarithm(const GF2X& value) const {
        int digit=-1;
        matches(value,[&](int i) {
            if (digit!=-1) throw std::logic_error("repeated discrete logarithm");
            digit=i;
        });
        return digit;
    }
};

// Read a single anchor and columns of fixed-width exponents, then verify in
// the original field. For both large primes, test every cubic directly.
void projective(int argc,char **argv) {
    ZZ mask;
    std::array<ZZ,4> primes;
    if (!(std::cin>>mask>>primes[0]>>primes[1]>>primes[2]>>primes[3]))
        throw std::runtime_error("incomplete group input");
    GF2XModulus field(decode(mask));
    const ZZ group=power2_ZZ(n)-1,low=primes[0]*primes[1],high=primes[2]*primes[3];
    if (deg(field)!=n || group%(low*high)!=0) throw std::runtime_error("invalid cubic field");
    const ZZ C=group/(low*high);
    std::ifstream anchor_file(argv[2],std::ios::binary), source(argv[3],std::ios::binary);
    Coordinate raw_anchor;
    anchor_file.read(reinterpret_cast<char*>(raw_anchor.data()),raw_anchor.size());
    std::vector<Coordinate> coords(349867);
    source.read(reinterpret_cast<char*>(coords.data()),coords.size()*sizeof(Coordinate));
    if (!anchor_file || !source || source.peek()!=EOF) throw std::runtime_error("invalid cubic coordinates");
    const auto anchor=GF2XFromBytes(raw_anchor.data(),raw_anchor.size());
    std::vector<ZZ> moduli{primes[0],primes[1]};
    if (argc==7) moduli.push_back(C);
    std::vector<std::vector<unsigned char>> digits(moduli.size());
    std::vector<std::vector<std::array<GF2X,256>>> powers(moduli.size());
    for (size_t k=0;k<moduli.size();++k) {
        const auto width=NumBytes(moduli[k]);
        std::ifstream input(argv[4+k],std::ios::binary);
        digits[k].resize(coords.size()*width);
        input.read(reinterpret_cast<char*>(digits[k].data()),digits[k].size());
        if (!input || input.peek()!=EOF) throw std::runtime_error("invalid exponent column");
        auto base=PowerMod(anchor,group/moduli[k],field);
        powers[k].resize(width);
        for (auto &row : powers[k]) {
            row[0]=GF2X(1);
            for (int d=1;d<256;++d) row[d]=MulMod(row[d-1],base,field);
            base=MulMod(row.back(),base,field);
        }
    }
    uint64_t large_exceptions=0;
    bool valid=true;
    #pragma omp parallel for schedule(dynamic,32) reduction(&&:valid) reduction(+:large_exceptions)
    for (size_t i=0;i<coords.size();++i) {
        const GF2X z=GF2XFromBytes(coords[i].data(),coords[i].size());
        if (IsZero(z) || deg(z)>=n) {valid=false;continue;}
        auto known=PowerMod(z,C,field);
        auto small=PowerMod(known,high,field),large=PowerMod(known,low,field);
        for (size_t k=0;k<moduli.size();++k) {
            auto target=k<2 ? PowerMod(small,primes[1-k],field) : PowerMod(z,low*high,field);
            GF2X expected(1);
            size_t width=powers[k].size();
            auto data=digits[k].data()+i*width;
            if (ZZFromBytes(data,width)>=moduli[k]) valid=false;
            for (size_t j=0;j<width;++j) expected=MulMod(expected,powers[k][j][data[j]],field);
            if (target!=expected) valid=false;
        }
        for (size_t j=2;j<4;++j)
            if (IsOne(PowerMod(large,primes[5-j],field))) ++large_exceptions;
    }
    if (!valid) throw std::runtime_error("cubic exponent failed original-field verification");
    std::cout<<"verified cubic norms "<<coords.size()<<" exponent columns "<<moduli.size()
             <<" large exceptions "<<large_exceptions<<std::endl;
}

void check(const char* input_name,const char* output_name) {
    ZZ mask;
    std::array<ZZ,4> primes;
    if (!(std::cin>>mask>>primes[0]>>primes[1]>>primes[2]>>primes[3]))
        throw std::runtime_error("expected a modulus and four prime factors");
    GF2XModulus field(decode(mask));
    if (deg(field)!=n || primes[0]!=36871 || primes[1]!=46703) throw std::runtime_error("wrong parameters");
    const ZZ group=power2_ZZ(n)-1, low=primes[0]*primes[1], high=primes[2]*primes[3];
    if (group%(low*high)!=0) throw std::runtime_error("incorrect group divisor");
    const ZZ cofactor=group/(low*high);
    std::vector<Coordinate> raw(entries);
    std::ifstream source(input_name,std::ios::binary);
    source.read(reinterpret_cast<char*>(raw.data()),entries*sizeof(Coordinate));
    if (!source || source.peek()!=EOF) throw std::runtime_error("wrong coordinate table size");
    const auto value=[&](int i) {return GF2XFromBytes(raw[i].data(),raw[i].size());};
    std::array<Dictionary,2> small,large;
    std::array<std::array<GF2X,q>,2> real;
    for (int j=0;j<2;++j) {
        GF2X base=PowerMod(value(0),group/primes[j],field), item(1);
        for (int i=0;i<primes[j];++i) {
            small[j].insert(item,i);
            item=MulMod(item,base,field);
        }
        if (!IsOne(item) || IsOne(base)) throw std::runtime_error("invalid small generator");
        for (int i=0;i<q;++i) {
            GF2X z=PowerMod(value(i),group/primes[j+2],field);
            auto linear=PowerMod(z,(primes[j+2]+1)/2,field);
            if (SqrMod(linear,field)!=z) throw std::runtime_error("wrong real square root");
            real[j][i]=linear;
            large[j].insert(linear,i+1);
            large[j].insert(InvMod(linear,field),-(i+1));
        }
    }
    std::vector<std::array<uint16_t,2>> digits(entries);
    bool valid=true;
    uint64_t failures=0;
    #pragma omp parallel for schedule(dynamic,32) reduction(&&:valid) reduction(+:failures)
    for (int i=0;i<entries;++i) {
        GF2X original=value(i);
        if (IsZero(original) || deg(original)>=n) {valid=false;continue;}
        GF2X z=PowerMod(original,cofactor,field);
        auto first=PowerMod(z,high,field), second=PowerMod(z,low,field);
        for (int j=0;j<2;++j) {
            const auto sp=PowerMod(first,primes[1-j],field);
            int log=small[j].logarithm(sp);
            if (log<0) valid=false;
            else digits[i][j]=static_cast<uint16_t>(log);
            if (i<q) continue;
            auto lp=PowerMod(second,primes[3-j],field);
            large[j].matches(lp,[&](int tag) {
                ++failures;
                #pragma omp critical
                std::cout<<"large exception irreducible "<<i<<' '<<tag<<' '<<primes[j+2]<<std::endl;
            });
        }
    }
    if (!valid) throw std::runtime_error("invalid field value or missing primary logarithm");
    for (int j=0;j<2;++j) {
        for (int a=0;a<q;++a) for (int b=a;b<q;++b) {
            auto quadratic=MulMod(real[j][a],real[j][b],field);
            large[j].matches(quadratic,[&](int tag) {
                int c=std::abs(tag)-1;
                if ((tag<0 && c<b) || (tag>0 && (c==a || c==b))) return;
                ++failures;
                std::cout<<"large exception split "<<a<<' '<<b<<' '<<tag<<' '<<primes[j+2]<<'\n';
            });
        }
    }
    std::ofstream out(output_name,std::ios::binary);
    out.write(reinterpret_cast<const char*>(digits.data()),sizeof(digits[0])*digits.size());
    if (!out) throw std::runtime_error("cannot write primary digits");
    std::cout<<"primary logarithm rows "<<entries<<" large exceptions "<<failures<<std::endl;
}
}
int main(int argc,char** argv) {
    if ((argc==6 || argc==7) && std::string(argv[1])=="--projective") {
        projective(argc,argv);
        return 0;
    }
    if (argc!=3) throw std::invalid_argument("expected coordinate input and packed log output");
    check(argv[1],argv[2]);
}
