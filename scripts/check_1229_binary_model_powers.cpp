// Screen projected rational images of binary Frobenius models against every sparse pair.
#include "compare_sparse_powers_1229.hpp"
using namespace sparse_comparison_1229;

GF2X from_mask(const ZZ& m) {
    GF2X f;
    for (long i=0;i<NumBits(m);++i) if (bit(m,i)) SetCoeff(f,i);
    return f;
}

int main(int argc,char** argv) {
    if (argc<2 || argc>3) throw std::runtime_error("usage: scanner sparse.poly [signature-directory]");
    const auto sparse=read_records(argv[1],sparse_rows);
    ZZ exponent,m;
    ZZ anchor;
    std::cin>>exponent>>anchor;
    std::vector<GF2X> models;
    while (std::cin>>m) models.push_back(from_mask(m));
    if (!std::cin.eof() || models.empty()) throw std::runtime_error("model input");

    std::vector<std::pair<GF2X,GF2X>> maps;
    for (int a=1;a<16;++a) for (int b=a+1;b<16;++b) {
        GF2X u=from_mask(to_ZZ(a)),v=from_mask(to_ZZ(b));
        if (IsOne(GCD(u,v)) && !IsZero(diff(u)*v+u*diff(v))) maps.emplace_back(u,v);
    }
    if (maps.size()!=60) throw std::runtime_error("rational maps");
    std::vector<std::array<int,3>> units;
    for (int i=-16;i<=16;++i) for (int j=-16;j<=16;++j) for (int k=-8;k<=8;++k) {
        if (i<0 || (i==0 && (j<0 || (j==0 && k<=0)))) continue;
        if (!(i%2 || j%2 || k%2)) continue;
        int pos=std::max(i,0)+std::max(j,0)+2*std::max(k,0);
        if (std::max(pos,pos-i-j-2*k)<=16) units.push_back({i,j,k});
    }
    if (units.size()!=3262) throw std::runtime_error("height count");
    size_t offset=models.size()*maps.size();
    std::vector<GF2X> projected(offset+units.size()+1);
    const GF2XModulus field_g(from_mask(anchor));
    #pragma omp parallel for schedule(dynamic,4)
    for (size_t i=0;i<units.size();++i) {
        GF2X value=to_GF2X(1);
        for (int j=0;j<3;++j) {
            int e=units[i][j];
            GF2X z=from_mask(to_ZZ(j==0 ? 2 : j==1 ? 3 : 7));
            if (e<0) z=InvMod(z,field_g);
            value=MulMod(value,PowerMod(z,std::abs(e),field_g),field_g);
        }
        GF2X y=PowerMod(value,exponent,field_g);
        auto& f=projected[offset+i];
        f=MinPolyMod(y,field_g);
        if (deg(f)!=degree || !IsZero(CompMod(f,y,field_g)))
            throw std::runtime_error("anchor projection");
    }
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<models.size();++i) {
        const auto& f=models[i];
        if (deg(f)!=degree || !IterIrredTest(f)) throw std::runtime_error("model");
        GF2XModulus field(f);
        for (size_t j=0;j<maps.size();++j) {
            const auto& [u,v]=maps[j];
            GF2X y=PowerMod(MulMod(u,InvMod(v,field),field),exponent,field);
            auto& g=projected[i*maps.size()+j];
            g=MinPolyMod(y,field);
            if (deg(g)!=degree || !IsZero(CompMod(g,y,field)))
                throw std::runtime_error("projection");
        }
    }
    std::cout<<"models "<<models.size()<<" maps "<<maps.size()<<std::endl;
    compare<36869>(sparse,projected,argc==3 ? argv[2] : nullptr);
}
