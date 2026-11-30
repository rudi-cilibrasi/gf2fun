// Enumerate every sparse chart of an irreducible binary seed in degrees 8--30.
// Compile with c++ -O3 -std=c++17 -fopenmp. Pass the degree and optionally --unfolded.
// Rows give outer mask, signed a, positive b, and all nonzero output exponents.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using Wide = int64_t;
struct Row {
    Wide a,b;
    std::vector<Wide> exponents;
};

std::vector<unsigned> irreducibles(unsigned degree) {
    const unsigned high = 1u<<degree;
    std::vector<unsigned char> composite(high/2);
    // Every odd monic composite has an odd monic divisor of degree <= degree/2.
    // Gray-code the multiplier's interior bits to produce all products exactly.
    for (unsigned j = 1; j <= degree/2; ++j) {
        const unsigned d = degree-j;
        for (unsigned f = (1u<<j)+1; f < (1u<<(j+1)); f += 2) {
            unsigned product = (f<<d)^f;
            for (unsigned i = 0; ; ) {
                composite[(product-high)/2] = true;
                if (++i == (1u<<(d-1))) break;
                product ^= f<<(__builtin_ctz(i)+1);
            }
        }
    }
    std::vector<unsigned> seeds;
    for (unsigned j=0;j<high/2;++j)
        if (!composite[j]) seeds.push_back(high+2*j+1);
    return seeds;
}

unsigned larger_power(unsigned x) {
    unsigned power=1;
    while (power<=x) power*=2;
    return power;
}

using Offsets = std::vector<std::vector<Wide>>;
const Offsets& submasks(unsigned k, Wide magnitude) {
    static thread_local std::map<std::pair<unsigned,Wide>,Offsets> cache;
    auto [entry,fresh]=cache.try_emplace({k,magnitude});
    if (fresh) {
        for (unsigned j=0;j<=k;++j) {
            const uint64_t n = j*magnitude;
            uint64_t sub = 0;
            std::vector<Wide> row;
            do {
                row.push_back(static_cast<Wide>(sub));
                sub=(sub-n)&n;
            } while (sub);
            entry->second.push_back(std::move(row));
        }
    }
    return entry->second;
}

std::vector<Wide> magnitudes(unsigned k,const std::vector<unsigned>& indices, bool unfolded) {
    unsigned gap=k;
    for (unsigned j:indices) if (j) gap=std::min(gap,j);
    const unsigned m=gap/(gap&-gap);
    const bool divisible = std::all_of(indices.begin(),indices.end(),
                                       [m](unsigned j){return j%m==0;});
    const unsigned q=larger_power(k);
    const unsigned width=larger_power(std::max<unsigned>(2*k*indices.size(),k*m));
    std::vector<Wide> values;
    for (Wide w=1;w<=k;w*=2) {
        if (m==1) values.push_back(w);
        // The optional independent scan uses a wider magnitude envelope.
        Wide limit=1LL*q*(m*m-1);
        if (unfolded) limit=3LL*q*width*(m+1)*(m+1)/w;
        if (divisible) limit=2*k*k/m;
        for (Wide e=2;e<=limit;e*=2)
            if ((e+1)%m==0) values.push_back(w*((e+1)/m));
    }
    return values;
}

unsigned rotate31(unsigned v,unsigned d) {
    return ((v<<d)&0x7fffffffu) | (v>>(31-d));
}

// Reduce F modulo X^31+1. For each shift residue, XOR the entries
// contributed by successive five-coefficient chunks of the outer mask.
// This projection can only decrease weight.
unsigned admissible_residues(unsigned k,unsigned mask,int sign,Wide a) {
    using Block = std::array<std::array<unsigned,31>,32>;
    static thread_local std::map<std::tuple<unsigned,int,Wide>,std::vector<Block>> cache;
    auto [entry,fresh]=cache.try_emplace({k,sign,a});
    auto& blocks=entry->second;
    if (fresh) {
        blocks.resize(k/5+1);
        for (unsigned i=0;i<=k;++i) {
            Wide n=(sign==1?i:k-i)*a;
            unsigned reduced=1;
            while (n) {
                Wide bit=n&-n;
                reduced ^= rotate31(reduced,bit%31);
                n -= bit;
            }
            auto& block=blocks[i/5];
            unsigned step=1u<<(i%5);
            for (unsigned r=0;r<31;++r) {
                auto row=rotate31(reduced,i*r%31);
                for(unsigned ix=0;ix<step;++ix) block[step+ix][r]=block[ix][r]^row;
            }
        }
    }
    std::array<unsigned,31> folded{};
    for (const auto& block:blocks) {
        const auto& row=block[mask&31];
        for (unsigned r=0;r<31;++r) folded[r]^=row[r];
        mask>>=5;
    }
    unsigned allowed=0;
    for (unsigned r=0;r<31;++r)
        if (__builtin_popcount(folded[r])<=5) allowed|=1u<<r;
    return allowed;
}

std::vector<Wide> shifts(unsigned k, int sign, Wide a,
                         const std::vector<int>& positions, const std::vector<unsigned>& indices,
                         const Offsets& terms, size_t largest, unsigned allowed) {
    std::vector<Wide> bs;
    const size_t size=positions.size();
    for (size_t i=0;i<size;++i) {
        if (terms[indices[largest]].size()>=6 && i!=largest) continue;
        const auto& source=terms[indices[i]];
        for (size_t j=0;j<size;++j) {
            if (i==j) continue;
            const int delta=positions[i]-positions[j];
            // With at least six source taps, one of these six must meet a
            // different summand. For smaller supports test every pair.
            for (size_t t=0;t<std::min<size_t>(6,source.size());++t) {
                for (Wide off:terms[indices[j]]) {
                    const Wide numerator=off-source[t];
                    if (numerator%delta) continue;
                    const Wide b=numerator/delta;
                    if (b>0 && ((a|b)&1) && ((allowed>>(b%31))&1) && std::max(b,std::abs(sign*a+b))<=k*a)
                        bs.push_back(b);
                }
            }
        }
    }
    std::sort(bs.begin(),bs.end());
    bs.erase(std::unique(bs.begin(),bs.end()),bs.end());
    return bs;
}

bool six_survive(Wide a, Wide b, const std::vector<int>& positions,
                 const std::vector<unsigned>& indices, const Offsets& terms, size_t largest) {
    unsigned survive=0;
    for (Wide off:terms[indices[largest]]) {
        const Wide degree=positions[largest]*b+off;
        bool odd=false;
        for (size_t j=0;j<positions.size();++j) {
            const Wide test=degree-positions[j]*b;
            if (test>=0 && (test&(indices[j]*a))==test) odd=!odd;
        }
        if (odd && ++survive==6) return true;
    }
    return false;
}

std::vector<Wide> exact_support(Wide b,const std::vector<int>& positions,
                                const std::vector<unsigned>& indices,const Offsets& terms) {
    std::vector<Wide> occurrences;
    for (size_t i=0;i<positions.size();++i)
        for (Wide t:terms[indices[i]]) occurrences.push_back(positions[i]*b+t);
    std::sort(occurrences.begin(),occurrences.end());
    std::vector<Wide> support;
    for (size_t i=0;i<occurrences.size();) {
        size_t j=i+1;
        while (j<occurrences.size() && occurrences[i]==occurrences[j]) ++j;
        if ((j-i)&1) support.push_back(occurrences[i]);
        i=j;
    }
    return support;
}

std::vector<Row> catalogue(unsigned k,unsigned outer,bool unfolded) {
    std::vector<Row> output;
    std::vector<int> positions;
    for (unsigned i=0;i<=k;++i)
        if ((outer>>i)&1) positions.push_back(i);
    for (int sign:{1,-1}) {
        std::vector<unsigned> indices;
        for (int i:positions) indices.push_back(sign==1?i:k-i);
        for (Wide a:magnitudes(k,indices,unfolded)) {
            const unsigned allowed=unfolded?0x7fffffffu:admissible_residues(k,outer,sign,a);
            if (!allowed) continue;
            const auto& terms=submasks(k,a);
            size_t largest=0;
            for (size_t i=1;i<indices.size();++i)
                if (terms[indices[i]].size()>terms[indices[largest]].size()) largest=i;
            for (Wide b:shifts(k,sign,a,positions,indices,terms,largest,allowed)) {
                if (six_survive(a,b,positions,indices,terms,largest)) continue;
                auto support=exact_support(b,positions,indices,terms);
                if (support.size()<=5) output.push_back({sign*a,b,std::move(support)});
            }
        }
    }
    std::sort(output.begin(),output.end(),[](const Row& a,const Row& b){
        return std::tie(a.a,a.b)<std::tie(b.a,b.b);
    });
    return output;
}
} // namespace

int main(int argc,char** argv) {
    const bool unfolded=argc==3 && std::string(argv[2])=="--unfolded";
    if (argc!=2 && !unfolded) {
        std::cerr<<"Usage: three-point-census OUTER-DEGREE [--unfolded]\n";
        return 1;
    }
    const int k=std::stoi(argv[1]);
    if (k<8 || k>30) throw std::invalid_argument("choose an outer degree from 8 through 30");
    const auto seeds=irreducibles(k);
    std::vector<std::vector<Row>> output(seeds.size());
    #pragma omp parallel for schedule(dynamic,4)
    for (size_t j=0;j<seeds.size();++j) output[j]=catalogue(k,seeds[j],unfolded);
    std::cout<<seeds.size()<<'\n';
    for (size_t j=0;j<seeds.size();++j) {
        for (const auto& row:output[j]) {
            std::cout<<seeds[j]<<' '<<row.a<<' '<<row.b;
            for (Wide t:row.exponents) std::cout<<' '<<t;
            std::cout<<'\n';
        }
    }
}
