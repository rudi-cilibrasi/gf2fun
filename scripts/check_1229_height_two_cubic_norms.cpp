// Compile with C++17, -O3 -march=native -fopenmp and NTL.
#define QUATERNARY_MOBIUS_NORMS_LIBRARY
#include "check_1229_quaternary_mobius_norms.cpp"

namespace {
constexpr size_t q = 1024, count = q*(q+1)/2;

struct LinearFactors {
    std::vector<CyclicValue> values, inverses;
    std::array<std::vector<Window>,2> windows;
    explicit LinearFactors(const std::vector<CyclicValue>& bank) {
        for (size_t i=0; i<q; ++i) {
            // A real scalar label represents the square of the B-linear norm.
            values.push_back(frobenius(bank[i],n-1));
            inverses.push_back(frobenius(bank[count+i],n-1));
            windows[0].push_back(window(values.back()));
            windows[1].push_back(window(inverses.back()));
        }
    }
};

// Each exact candidate is checked against complete Frobenius orbits, including
// collisions of the directory tag. A positive match retains its factor indices.
void scan(const SparseDirectory& roots, const LinearFactors& linears,
          const CyclicValue& left, bool divide, size_t start, long a, long b,
          const GF2XModulus& field, uint64_t& probes, uint64_t& matches) {
    for (size_t first=start; first<q; first+=32) {
        const size_t end=std::min(q, first+32);
        Word hashes[32];
        for (size_t i=first; i<end; ++i) {
            hashes[i-first]=hash_index(product_window(left,linears.windows[divide][i]));
            roots.prefetch(hashes[i-first]);
        }
        for (size_t i=first; i<end; ++i) {
            if (divide && (long(i)==a || long(i)==b)) continue;
            ++probes;
            if (!roots.possible(hashes[i-first])) continue;
            auto value=multiply(left,divide ? linears.inverses[i] : linears.values[i],field);
            for (auto [row,shift] : roots.exact(value)) {
                ++matches;
                #pragma omp critical
                std::cout<<"match "<<a<<' '<<b<<' '<<i<<' '<<divide<<' '<<row<<' '<<shift<<std::endl;
            }
        }
    }
}

void census(const SparseDirectory& roots,const std::vector<CyclicValue>& bank,
            const std::vector<CyclicValue>& sparse) {
    LinearFactors linears(bank);
    GF2XModulus field(cyclotomic);
    auto identity=canonical(GF2X(1));
    if (!roots.exact(identity).empty()) throw std::runtime_error("identity lies in sparse projection");
    // Plant a quotient in this exact input chart and check both its window and its full equality.
    for (size_t i : {0UL,123UL,1023UL}) {
        auto target=frobenius(sparse[i], int(i));
        auto numerator=multiply(target,linears.values[i],field);
        auto product=multiply(numerator,linears.inverses[i],field);
        auto key=product_window(numerator,linears.windows[1][i]);
        auto hits=roots.exact(product);
        if (product!=target || key!=orbit_window(target,0) || !roots.possible(hash_index(key)) ||
            std::find(hits.begin(),hits.end(),std::pair<size_t,int>(i,i))==hits.end())
            throw std::runtime_error("planted cubic-norm control failed");
    }
    uint64_t polynomials=0,fractions=0,matches=0;
    // Each monic irreducible quadratic, with a rational zero or pole.
    #pragma omp parallel for schedule(dynamic,32) reduction(+: polynomials,fractions,matches)
    for (size_t i=q; i<count; ++i) {
        scan(roots,linears,bank[i],false,0,-1,i,field,polynomials,matches);
        scan(roots,linears,bank[i],true,0,-1,i,field,fractions,matches);
    }
    // Each split monic quadratic, with a third zero (sorted) or a relatively prime pole.
    #pragma omp parallel for schedule(dynamic,1) reduction(+: polynomials,fractions,matches)
    for (size_t a=0; a<q; ++a) {
        for (size_t b=a; b<q; ++b) {
            auto pair=multiply(linears.values[a],linears.values[b],field);
            scan(roots,linears,pair,false,b,a,b,field,polynomials,matches);
            scan(roots,linears,pair,true,0,a,b,field,fractions,matches);
        }
    }
    const uint64_t cubes=q*q*q;
    if (polynomials!=(2*cubes+q)/3 || fractions!=cubes-q*q)
        throw std::runtime_error("incomplete degree-three census");
    std::cout<<"cubic polynomials "<<polynomials<<" coprime fractions "<<fractions
             <<" exact matches "<<matches<<std::endl;
}
}

int main(int argc,char** argv) {
    if (argc==4 && std::string(argv[1])=="--projective") {
        auto sparse=read_values(argv[2],639166);
        auto cubics=read_values(argv[3],349867);
        SparseDirectory roots(sparse);
        uint64_t matches=0;
        #pragma omp parallel for schedule(dynamic,128) reduction(+:matches)
        for (size_t i=0;i<cubics.size();++i) {
            if (!roots.possible(hash_index(orbit_window(cubics[i],0)))) continue;
            for (auto [row,shift] : roots.exact(cubics[i])) {
                ++matches;
                #pragma omp critical
                std::cout<<"projective match "<<i<<' '<<row<<' '<<shift<<std::endl;
            }
        }
        std::cout<<"irreducible cubics "<<cubics.size()<<" exact matches "<<matches<<std::endl;
        return 0;
    }
    if (argc!=3) throw std::invalid_argument("expected projected sparse file and signed norm bank");
    auto sparse=read_values(argv[1],639166);
    auto bank=read_values(argv[2],2*count);
    SparseDirectory roots(sparse);
    census(roots,bank,sparse);
}
