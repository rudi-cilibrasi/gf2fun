// Bound prime-index failures for one-bit changes of the 9332 substitutions.
// Build with C++17, -O3, -fopenmp, NTL and GMP.
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main

int main(int argc, char** argv) {
    if (argc!=2) throw std::invalid_argument("expected multiplier coordinate bank");
    ZZ modulus,known;
    if (!(std::cin>>modulus>>known)) throw std::invalid_argument("missing field parameters");
    const GF2XModulus field(binary(modulus));
    const ZZ group=power2_ZZ(n)-1;
    constexpr size_t count=9332;
    std::ifstream in(argv[1],std::ios::binary | std::ios::ate);
    if (in.tellg()!=std::streamoff(sizeof(Bits)*(count+2)))
        throw std::runtime_error("incorrect multiplier count");
    std::vector<Bits> values(count+2);
    in.seekg(0);
    if (!in.read(reinterpret_cast<char*>(values.data()),sizeof(Bits)*values.size()))
        throw std::runtime_error("truncated multiplier bank");
    auto element=[](const Bits& r) {
        return GF2XFromBytes(reinterpret_cast<const unsigned char*>(r.data()),sizeof(Bits));
    };
    const GF2X inverse=InvMod(element(values[1]),field);
    for (int k=0; k<4; ++k) {
        ZZ prime;
        if (!(std::cin>>prime) || prime<=1 || known%prime!=0 || group%prime!=0)
            throw std::invalid_argument("invalid known prime");
        const ZZ exponent=group/prime;
        std::vector<Bits> tags(count+1);
        const Bits identity=low_bits(GF2X(1));
        tags[0]=identity;
        #pragma omp parallel for schedule(dynamic,32)
        for (size_t i=0; i<count; ++i) {
            const GF2X ratio=MulMod(element(values[i+2]),inverse,field);
            const GF2X component=PowerMod(ratio,exponent,field);
            tags[i+1]=std::min(low_bits(component),low_bits(InvMod(component,field)));
        }
        std::sort(tags.begin(),tags.end());
        size_t largest=0, identities=0;
        for (auto it=tags.begin(); it!=tags.end();) {
            const auto next=std::upper_bound(it,tags.end(),*it);
            const auto size=static_cast<size_t>(next-it);
            largest=std::max(largest,size);
            if (*it==identity) identities=size;
            it=next;
        }
        std::cout<<prime<<' '<<largest<<' '<<identities<<'\n';
    }
}
