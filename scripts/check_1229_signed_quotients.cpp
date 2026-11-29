// Compare signed binary quotients with powers of all projected pentanomial roots.
#include "partner_shift_traces_1229.hpp"
#include "projected_trace_cache_1229.hpp"
#include "signed_quotient_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace NTL;
using namespace projected_trace_cache_1229;
constexpr int n = 1229;

using namespace signed_quotient_1229;

void scan(const char* cache, const std::vector<Taps>& taps, const ZZ& k, const ZZ& c,
          const GF2X& dense, const GF2X& r, int first, int stop, bool planted) {
    const SparsePowerIndex index(cache,taps.size());
    const GF2XModulus field(pentanomial({2,6,15}));
    const auto generator = transport(dense,r,field);
    auto h = PowerMod(generator,k,field);
    const auto rows = signed_digits_1229::representatives(3);
    if (first<0 || stop>int(rows.size()) || first>=stop) throw std::invalid_argument("invalid range");
    if (planted) {
        const auto d = rows[first];
        ZZ den=signed_value(d);
        // The plus numerator at t=103 must recover the actual Seroussi projection cubed.
        auto multiplier = (3*den*InvMod((power2_ZZ(103)+1)%c,c))%c;
        h = PowerXMod(k*multiplier,field);
    }
    const FixedBase fixed(h,NumBits(c),field);
    const partner_shift_traces::NormalBasis basis(field,true);
    const auto trace = TraceVec(field.val());
    long long compared=0, survivors=0, full=0, exact=0, checks=0, recovered=0;
    #pragma omp parallel for schedule(dynamic,8) reduction(+:compared,survivors,full,exact,checks,recovered)
    for (int j=first; j<stop; ++j) {
        const auto d=rows[j];
        const ZZ exponent=signed_value(d);
        const ZZ inverse=InvMod(exponent%c,c);
        const auto u=fixed.power(inverse,field);
        if ((j==first || j%8192==0) && u!=PowerMod(h,inverse,field))
            throw std::runtime_error("incorrect fixed-base power");
        const auto left=basis.powers(u,field,true);
        for (int sign:{1,-1}) {
            const auto partner=sign>0?u:InvMod(u,field.val());
            const auto keys=basis.correlate(left,basis.powers(partner,field,false));
            for (int t=0; t<=n/2; ++t) {
                if (t==1 || (t==0 && sign<0)) continue;
                ++compared;
                const auto key=keys[t];
                const bool possible=index.has_prefix(key);
                const bool sample=(j==first || j%8192==0) && (t==0 || t==103 || t==614);
                if (!possible && !sample) continue;
                const auto shifted=basis.conjugate(left[0],t);
                if (sample && shifted!=PowerMod(u,power2_ZZ(t),field))
                    throw std::runtime_error("incorrect normal-basis rotation");
                const auto w=MulMod(shifted,partner,field);
                const auto bits=signature(ProjectPowers(trace,128,w,field),1);
                if (std::uint32_t(bits)!=key) throw std::runtime_error("incorrect trace correlation");
                checks+=sample;
                if (!possible) continue;
                ++survivors;
                const auto range=index.matches(bits);
                for (auto it=range.first; it!=range.second; ++it) {
                    ++full;
                    const auto actual=taps[it->index/8];
                    const int m=signed_exponent(it->index%8);
                    if (!is_sparse_conjugate(w,field,actual,m,k)) continue;
                    ++exact;
                    if (planted && actual==Taps{2,6,15} && m==3 && t==103 && sign==1 && j==first) ++recovered;
                    #pragma omp critical
                    std::cout<<"match "<<actual[0]<<' '<<actual[1]<<' '<<actual[2]
                             <<" sparse power "<<m<<" numerator "<<t<<' '<<sign
                             <<" denominator row "<<j<<std::endl;
                }
            }
        }
    }
    std::cout<<"interval "<<first<<' '<<stop<<" comparisons "<<compared<<" survivors "<<survivors
             <<" full "<<full<<" exact "<<exact<<" controls "<<checks<<std::endl;
    if (compared!=1227LL*(stop-first) || (planted && recovered!=1)) throw std::runtime_error("failed range or planted control");
}
}

int main(int argc,char** argv) {
    if (argc<3) return 1;
    signed_quotient_1229::Input input;
    if (!input.read(std::cin)) return 1;
    std::string mode=argv[1];
    if (mode=="build") { build_cache(argv[2],input.taps,input.projection); return 0; }
    if (argc!=5 || (mode!="scan" && mode!="control")) return 1;
    scan(argv[2],input.taps,input.projection,input.cofactor,binary(input.dense_mask),
         binary(input.sparse_root),std::stoi(argv[3]),std::stoi(argv[4]),mode=="control");
}
