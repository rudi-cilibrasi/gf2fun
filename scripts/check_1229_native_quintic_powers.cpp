// Verify the binary norms, their first prime projections and all circle products.
// Arguments: matrix prefix, output path for logarithms. The binary modulus
// is recovered from the native relation. Build with C++17, -fopenmp -lntl -lgmp.
#define main common_roots_main
#include "check_1229_common_roots.cpp"
#undef main
#include <unordered_map>
#include <omp.h>
using std::uint32_t;
namespace {
constexpr long q = 1024, primary = 36871;
std::vector<uint32_t> read_words(const std::string& name) {
    std::ifstream input(name,std::ios::binary|std::ios::ate);
    const auto bytes = input.tellg();
    if(bytes<=0 || bytes%4) throw std::runtime_error("invalid matrix file: "+name);
    std::vector<uint32_t> words(size_t(bytes)/4);
    input.seekg(0);
    if(!input.read(reinterpret_cast<char*>(words.data()),bytes))
        throw std::runtime_error("incomplete matrix file: "+name);
    return words;
}
std::string field_key(const GF2X& z) {
    std::string key(154,'\0');
    BytesFromGF2X(reinterpret_cast<unsigned char*>(key.data()),z,key.size());
    return key;
}
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    const GF2X t(1,1), u=polynomial(to_ZZ(12)), v=polynomial(to_ZZ(55));
    GF2X parent;
    for(long i=0;i<=5;i++){
        if(IsOne(coeff(u,i)))SetCoeff(parent,q*i);
        if(IsOne(coeff(v,i)))SetCoeff(parent,q*i+1);
    }
    GF2XModulus ambient(parent);
    GF2X frobenius=t;
    for(int i=0;i<1229;i++)SqrMod(frobenius,frobenius,ambient);
    GF2X modulus=GCD(frobenius+t,parent);
    modulus/=GCD(modulus,t*t+t);
    if(deg(modulus)!=1229 || !IterIrredTest(modulus))
        throw std::invalid_argument("incorrect native field");
    const GF2XModulus field(modulus);
    const auto tq=PowerMod(t,q,field);
    if(MulMod(t,CompMod(v,tq,field),field)!=CompMod(u,tq,field))
        throw std::runtime_error("native rational relation failed");
    const auto labels=read_words(std::string(argv[1])+".labels");
    const auto src=read_words(std::string(argv[1])+".source");
    const auto cmp=read_words(std::string(argv[1])+".compact");
    const size_t rows=93298;
    if(labels.size()!=52488 || src.size()!=rows*(q+1) || cmp.size()!=6*rows)
        throw std::runtime_error("incomplete native matrix");
    const auto e=(power2_ZZ(1229)-1)/primary;
    const auto a=PowerMod(t,20*e,field);
    if(IsOne(a))throw std::runtime_error("trivial anchor projection");
    std::unordered_map<std::string,long> table;
    GF2X current=to_GF2X(1);
    for(long i=0;i<primary;i++){
        table.emplace(field_key(current),i);
        current=MulMod(current,a,field);
    }
    std::vector<GF2X> values(labels.size());
    std::vector<uint32_t> logs(labels.size());
    const auto& lookup=table;
    #pragma omp parallel for schedule(dynamic,32)
    for(size_t i=0;i<labels.size();i++){
        const GF2X f=polynomial(to_ZZ(labels[i]));
        if(deg(f)<=0 || 20%deg(f) || !IterIrredTest(f))
            throw std::runtime_error("invalid binary norm label");
        values[i]=power(f,20/deg(f));
        logs[i]=lookup.at(field_key(PowerMod(values[i],e,field)));
    }
    const auto denominator=InvMod(power(v,20),modulus);
    const auto denominator_digit=lookup.at(field_key(PowerMod(power(v,20),e,field)));
    bool valid=true;
    #pragma omp parallel for schedule(dynamic,32) reduction(&&:valid)
    for(size_t i=0;i<rows;i++){
        GF2X left=to_GF2X(1),right=denominator;
        long sum=0,other=-denominator_digit;
        for(int j=0;j<=q;j++){
            const auto id=src[i*(q+1)+j];
            MulMod(left,left,values.at(id),field);
            sum+=logs[id];
        }
        for(int j=0;j<6;j++){
            const auto id=cmp[6*i+j];
            if(id==UINT32_MAX)continue;
            MulMod(right,right,values.at(id),field);
            other+=logs[id];
        }
        for(int k=0;k<10;k++) SqrMod(right,right,field);
        if(left!=right || (sum-q*other)%primary)valid=false;
    }
    if(!valid)throw std::runtime_error("native row failed in original field");
    std::ofstream out(argv[2],std::ios::binary);
    if(!out.write(reinterpret_cast<const char*>(logs.data()),4*logs.size()))
        throw std::runtime_error("cannot save checked primary logarithms");
    std::cout<<labels.size()<<" individual primary powers and "<<rows
             <<" complete signed norm products verified in the original field.\n";
}
