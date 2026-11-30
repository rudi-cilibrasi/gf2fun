// Optional direct cofactor search for the literal Seroussi root.
// Build with the same NTL/GMP and OpenMP flags as the adjacent additive-fibre verifier.
#define main height_two_norms_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main

namespace {
template<class T>
std::vector<T> read_file(const char* path, size_t rows) {
    std::ifstream f(path,std::ios::binary|std::ios::ate);
    if (!f || f.tellg()!=std::streamoff(rows*sizeof(T))) throw std::runtime_error("incorrect input size");
    std::vector<T> result(rows);
    f.seekg(0);
    if (!f.read(reinterpret_cast<char*>(result.data()),rows*sizeof(T))) throw std::runtime_error("short input");
    return result;
}

CyclicValue multiply(const CyclicValue& a,const CyclicValue& b,const GF2XModulus& field) {
    return canonical(MulMod(as_polynomial(a)%cyclotomic,as_polynomial(b)%cyclotomic,field));
}
CyclicValue invert(const CyclicValue& a) {
    return canonical(InvMod(as_polynomial(a)%cyclotomic,cyclotomic));
}

// Least cyclic window of 64 consecutive normal coefficients. Frobenius rotates
// the length-1229 word. A hit on this filter still requires full field equality.
Word orbit_key(const CyclicValue& z,const std::array<int,n>& positions) {
    std::array<Word,22> w{};
    for (int i=0; i<n; ++i) w[i/64] |= Word(get(z,positions[i])) << (i%64);
    for (int i=0; i<64; ++i) w[(n+i)/64] |= ((w[0]>>i)&1UL) << ((n+i)%64);
    Word least=~Word(0);
    for (int i=0; i<n; ++i) {
        const int k=i%64;
        Word value=w[i/64]>>k;
        if (k) value |= w[i/64+1] << (64-k);
        least=std::min(least,value);
    }
    return least;
}

std::vector<CyclicValue> products(const std::vector<CyclicValue>& terms,int offset,const GF2XModulus& field) {
    std::vector<CyclicValue> out(1024);
    out[0]=canonical(GF2X(1));
    for (int m=1; m<1024; ++m)
        out[m]=multiply(out[m&(m-1)],terms[offset+__builtin_ctz(m)],field);
    return out;
}

void scan_complements(const char* signed_path,const char* cubic_path,const char* split_path) {
    ZZ modulus,period,k,root_mask;
    if (!(std::cin>>modulus>>period>>k>>root_mask)) throw std::runtime_error("missing field parameters");
    const GF2XModulus field(binary(modulus)),cycl(cyclotomic);
    const ZZ group=power2_ZZ(n)-1;
    if (deg(field)!=n || k<=1 || group%k!=0) throw std::runtime_error("invalid projection");
    std::vector<Bits> basis(n);
    for (int i=0; i<n; ++i) basis[i][i/64] |= 1UL<<(i%64);
    CoordinateMap to_normal(binary(period),field,basis);
    auto projected=[&](const GF2X& v) {
        return canonical(from_normal_basis(to_normal(PowerMod(v,k,field))));
    };
    const auto root=projected(PowerMod(binary(root_mask),10*power2_ZZ(654),field));
    auto norms=read_file<CyclicValue>(signed_path,2*count);
    std::vector<CyclicValue> numerator,denominator;
    for (int j=0; j<20; ++j) {
        size_t i;
        if (!(std::cin>>i) || i>=count || multiply(norms[i],norms[count+i],cycl)!=canonical(GF2X(1)))
            throw std::runtime_error("incorrect scalar factor");
        numerator.push_back(norms[i]);
        denominator.push_back(norms[count+i]);
    }
    // Three offsets are supplied as logarithms of W0^K. Other individual
    // entries are original binary coordinates, projected here independently.
    std::vector<CyclicValue> refs;
    for (int j=0; j<3; ++j) {
        ZZ e;
        if (!(std::cin>>e) || e<0 || e>=group/k) throw std::runtime_error("incorrect known offset");
        refs.push_back(canonical(PowerMod(as_polynomial(norms[0])%cyclotomic,e,cycl)));
    }
    for (int i=0; i<806; ++i) {
        ZZ value;
        if (!(std::cin>>value) || value<=0 || NumBits(value)>n) throw std::runtime_error("missing norm coordinate");
        refs.push_back(projected(binary(value)));
    }
    if (std::cin>>std::ws && !std::cin.eof()) throw std::runtime_error("extra input coordinates");
    refs.reserve(1465979);
    refs.insert(refs.end(),norms.begin(),norms.begin()+count);
    auto cubics=read_file<CyclicValue>(cubic_path,349867);
    refs.insert(refs.end(),cubics.begin(),cubics.end());

    const auto split=read_file<std::array<uint32_t,3>>(split_path,262656);
    std::vector<int> by_parameter(q*q,-1);
    std::vector<CyclicValue> fibres;
    const auto one=canonical(GF2X(1));
    for (auto [t,a,b]:split) {
        if (t>=q*q || a>=count || b>count || by_parameter[t]>=0) throw std::runtime_error("invalid split fibre");
        by_parameter[t]=fibres.size();
        fibres.push_back(multiply(norms[a],b==count?one:norms[b],cycl));
    }
    refs.insert(refs.end(),fibres.begin(),fibres.end());
    for (auto [t,a,b]:split)
        if (a!=b) refs.push_back(multiply(norms[a],b==count?one:norms[count+b],cycl));
    for (size_t i=0; i<split.size(); ++i) {
        uint32_t t=split[i][0]^1U;
        const int j=by_parameter[std::min(t,t^(t>>10))];
        if (j>int(i)) refs.push_back(multiply(fibres[i],invert(fibres[j]),cycl));
    }
    if (refs.size()!=1465978) throw std::runtime_error("incorrect reference catalogue size");
    auto left=products(denominator,0,cycl), right=products(denominator,10,cycl);
    auto inverse_left=products(numerator,0,cycl), inverse_right=products(numerator,10,cycl);
    const auto inverse_root=invert(root);
    for (int i=0; i<1024; ++i) {
        left[i]=multiply(root,left[i],cycl);
        inverse_left[i]=multiply(inverse_root,inverse_left[i],cycl);
    }
    const size_t plant_id=refs.size();
    refs.push_back(frobenius(invert(multiply(left[123],right[456],cycl)),137));
    std::array<int,n> positions;
    int position=1;
    for (auto& value:positions) { value=position; position=2*position%p; }
    std::vector<std::pair<Word,int>> directory;
    directory.reserve(refs.size());
    for (size_t i=0; i<refs.size(); ++i) directory.emplace_back(orbit_key(refs[i],positions),i);
    std::sort(directory.begin(),directory.end());

    uint64_t queries=0, matches=0, controls=0, candidates=0;
    for (int inverse=0; inverse<2; ++inverse) {
        const auto& a=inverse?inverse_left:left;
        const auto& b=inverse?inverse_right:right;
        for (int j=0; j<1024; ++j) for (int i=0; i<1024; ++i) {
            const int mask=i+1024*j;
            const auto v=multiply(a[i],b[j],cycl);
            const Word key=orbit_key(v,positions);
            ++queries;
            auto it=std::lower_bound(directory.begin(),directory.end(),std::make_pair(key,-1));
            for (; it!=directory.end() && it->first==key; ++it) {
                ++candidates;
                for (int shift=0; shift<n; ++shift) {
                    if (frobenius(v,shift)!=refs[it->second]) continue;
                    if (size_t(it->second)!=plant_id) {
                        ++matches;
                        std::cout<<"match "<<mask<<" "<<inverse<<" "<<shift<<" "<<it->second<<"\n";
                    } else {
                        ++controls;
                        if (mask!=123+1024*456 || inverse!=1 || shift!=137)
                            throw std::runtime_error("incorrect planted equality");
                    }
                }
            }
        }
    }
    if (queries!=(size_t(1)<<21) || controls!=1 || matches) throw std::runtime_error("direct-search discrepancy");
    std::cout<<"Verified "<<queries<<" signed subset probes against "<<plant_id<<" references, "
             <<matches<<" matches, "<<candidates<<" candidate keys and "<<controls<<" planted equality.\n";
}
}

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("expected signed scalar bank, projected cubic bank and split fibre labels");
    scan_complements(argv[1],argv[2],argv[3]);
}
