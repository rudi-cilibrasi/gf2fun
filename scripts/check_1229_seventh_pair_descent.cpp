// Verify the common degree-eight norm descent for the seventh-power sparse pair.
// The Python driver supplies the certified field, both literal roots, and line indices.
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"

namespace {
using Weights = std::map<ZZ,long>;
using Leaf = std::array<unsigned char,21>;

void require(bool ok,const char* message) {
    if (!ok) throw std::runtime_error(message);
}

GF2X read_polynomial() {
    ZZ z;
    require(bool(std::cin>>z) && z>0,"invalid polynomial mask");
    return from_integer(z);
}

long read_index() {
    long index;
    require(bool(std::cin>>index) && index>0 && index<=453,"invalid pencil index");
    return index;
}

void sparse_root(const GF2X& x,const std::array<long,3>& taps,const GF2XModulus& H) {
    GF2X result = PowerMod(x,1229,H)+1;
    for (auto d:taps) result += PowerMod(x,d,H);
    require(IsZero(result),"incorrect sparse root");
}

Edges split(const GF2X& parent,long index,const GF2XModulus& H) {
    require(IterIrredTest(parent),"reducible parent");
    GF2E::init(parent);
    QuadraticTarget target(deg(parent));
    Matrix matrix;
    require(find_pencil(target,index-1,1,true,matrix)==index,"recorded line fails");
    auto edges = expand(target,matrix);
    long plus=0,minus=0;
    for (const auto& [mask,m]:edges) {
        require(2*(NumBits(mask)-1)==deg(parent) && m[0]+m[1]==1,"unexpected child degree or multiplicity");
        plus+=m[0]; minus+=m[1];
    }
    require(plus==1025 && minus==4,"incorrect source or compact count");
    verify_field_identity(parent,edges,H);
    return edges;
}

void verify(bool first_only) {
    const auto f=read_polynomial(), u=read_polynomial(), v=read_polynomial(), w=read_polynomial();
    const auto a=read_polynomial(), d=read_polynomial();
    require(deg(f)==1229 && IterIrredTest(f) && deg(a)==640 && deg(d)==640,"incorrect field or places");
    const GF2XModulus H(f);
    sparse_root(u,{166,249,332},H);
    sparse_root(v,{332,726,1089},H);
    const ZZ q(1024), shift=power2_ZZ(284);
    require(PowerMod(u,7,H)==PowerMod(v,shift,H),"incorrect seventh-power link");
    const GF2X target=MulMod(u,InvMod(w,f),H);
    require(MulMod(target,d,H)==a,"incorrect common root quotient");

    Weights first;
    std::map<long,GF2X> products;
    auto multiply = [&](long weight,const ZZ& mask) {
        auto it=products.emplace(weight,GF2X(1)).first;
        MulMod(it->second,it->second,from_integer(mask),H);
    };
    auto check_product = [&](const ZZ& exponent) {
        GF2X product(1);
        for (const auto& [weight,value]:products)
            MulMod(product,product,PowerMod(value,weight,H),H);
        require(product==PowerMod(target,exponent,H),"aggregate product failed");
        const auto rooted=MulMod(product,PowerMod(w,exponent,H),H);
        require(rooted==PowerMod(u,exponent,H) && PowerMod(rooted,7,H)==PowerMod(v,shift*exponent,H),
                "aggregate does not recover both original roots");
    };
    for (const auto& [place,sign]:{std::pair{a,1L},std::pair{d,-1L}}) {
        for (const auto& [mask,side]:split(place,read_index(),H)) {
            const long weight=sign*(side[0]-1024*side[1]);
            require(first.emplace(mask,weight).second,"repeated first-level place");
            multiply(weight,mask);
        }
    }
    require(first.size()==2058,"incorrect first-level support");
    check_product(q);
    std::cout<<"Both sparse-root equations have 2058 distinct relative-degree-16 norms.\n";
    if (first_only) return;

    products.clear();
    std::vector<Leaf> support;
    support.reserve(first.size()*1029);
    std::map<long,long> counts;
    for (const auto& [parent,coefficient]:first) {
        const auto edges=split(from_integer(parent),read_index(),H);
        for (const auto& [child,m]:edges) {
            const long weight=coefficient*(m[0]-1024*m[1]);
            multiply(weight,child);
            ++counts[weight];
            Leaf key{};
            BytesFromZZ(key.data(),child,key.size());
            support.push_back(key);
        }
    }
    require(bool(std::cin>>std::ws) || std::cin.eof(),"unreadable input");
    require(std::cin.eof(),"additional line indices");
    std::sort(support.begin(),support.end());
    require(std::adjacent_find(support.begin(),support.end())==support.end(),"repeated degree-160 place");
    require(counts==std::map<long,long>{{-1048576,16},{-1024,8200},{-1,1050625},
                                       {1,1050625},{1024,8200},{1048576,16}},
            "incorrect signed second-level profile");
    check_product(q*q);
    std::cout<<"Verified 2117682 distinct relative-degree-eight norms and both complete signed products.\n";
}
}

int main(int argc,char** argv) {
    try {
        const bool first=argc==2 && std::string(argv[1])=="--first";
        require(argc==1 || first,"unexpected arguments");
        verify(first);
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
