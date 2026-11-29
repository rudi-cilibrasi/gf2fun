// Compare three-digit numerators over two-digit denominators with all projected sparse-root powers.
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
using signed_digits_1229::Digits;

struct NumeratorGroup {
    int a, sign_a;
    std::array<std::vector<std::pair<int,int>>,2> shifts; // (third-digit shift, canonical row)
};

std::vector<NumeratorGroup> group_numerators(const std::vector<Digits>& rows, int first_triple) {
    std::vector<NumeratorGroup> groups;
    for (int a=2; 3*a<=n; ++a)
        for (int sign : {1,-1}) groups.push_back({a,sign,{}});
    for (int row=first_triple; row<int(rows.size()); ++row) {
        const auto& d = rows[row];
        auto& group = groups.at(2*(d.a-2) + (d.sign_a<0));
        if (group.a!=d.a || group.sign_a!=d.sign_a || d.b<=d.a || d.b>=n)
            throw std::runtime_error("unexpected signed-digit representative");
        group.shifts[d.sign_b<0].emplace_back(d.b,row);
    }
    return groups;
}

void scan(const char* path, const std::vector<Taps>& taps, const ZZ& k, const ZZ& c,
          const GF2X& dense, const GF2X& root, int first, int stop, bool planted) {
    const SparsePowerIndex index(path,taps.size());
    const auto numerators = signed_digits_1229::representatives(3);
    const auto denominators = signed_digits_1229::representatives(2);
    if (numerators.size()!=1000827 || denominators.size()!=1227 ||
        first<0 || first>=stop || stop>int(denominators.size()))
        throw std::invalid_argument("unexpected enumeration or denominator range");
    const auto groups = group_numerators(numerators,denominators.size());
    const GF2XModulus field(pentanomial({2,6,15}));
    auto h = PowerMod(transport(dense,root,field),k,field);
    constexpr int control_row = 9422;
    const auto control_exp = signed_value(numerators.at(control_row)) % c;
    if (planted) {
        const ZZ multiplier = (3*signed_value(denominators[first])*InvMod(control_exp,c)) % c;
        h = PowerXMod(k*multiplier,field);
    }
    const FixedBase fixed(h,NumBits(c),field);
    const partner_shift_traces::NormalBasis basis(field,true);
    const auto trace = TraceVec(field.val());
    long long compared=0, survivors=0, full=0, exact=0, samples=0, recovered=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:compared,survivors,full,exact,samples,recovered)
    for (int j=first; j<stop; ++j) {
        const ZZ inverse = InvMod(signed_value(denominators[j])%c,c);
        const auto u = fixed.power(inverse,field);
        const bool audit = j==first || j%64==0;
        if (audit && u!=PowerMod(h,inverse,field)) throw std::runtime_error("incorrect denominator power");
        std::array<std::vector<GF2X>,2> conjugates;
        std::array<partner_shift_traces::Sequence,2> left;
        for (int sign=0; sign<2; ++sign) {
            auto& powers = conjugates[sign];
            powers.resize(n);
            powers[0] = sign ? InvMod(u,field.val()) : u;
            for (int b=1; b<n; ++b) SqrMod(powers[b],powers[b-1],field);
            if (SqrMod(powers.back(),field)!=powers[0]) throw std::runtime_error("incorrect Frobenius orbit");
            left[sign] = basis.powers(powers[0],field,true);
        }
        auto check = [&](std::uint32_t key, int row, const GF2X& factor, const GF2X& other) {
            ++compared;
            const bool sample = audit && (row==0 || row==12 || row==1019 || row==control_row ||
                                          row==500000 || row==int(numerators.size())-1);
            const bool possible = index.has_prefix(key);
            if (!possible && !sample) return;
            const auto actual = MulMod(factor,other,field);
            if (sample) {
                if (actual!=PowerMod(u,signed_value(numerators[row])%c,field))
                    throw std::runtime_error("incorrect signed numerator");
                ++samples;
            }
            const auto bits = signature(ProjectPowers(trace,128,actual,field),1);
            if (std::uint32_t(bits)!=key) throw std::runtime_error("incorrect cyclic trace correlation");
            if (!possible) return;
            ++survivors;
            const auto range = index.matches(bits);
            for (auto it=range.first; it!=range.second; ++it) {
                ++full;
                const auto supp = taps[it->index/8];
                const int m = signed_exponent(it->index%8);
                if (!is_sparse_conjugate(actual,field,supp,m,k)) continue;
                ++exact;
                if (planted && j==first && row==control_row && supp==Taps{2,6,15} && m==3) ++recovered;
                #pragma omp critical
                std::cout<<"match "<<supp[0]<<' '<<supp[1]<<' '<<supp[2]
                         <<" sparse power "<<m<<" numerator row "<<row<<" denominator row "<<j<<std::endl;
            }
        };
        const GF2X one(1);
        check(std::uint32_t(signature(ProjectPowers(trace,128,u,field),1)),0,u,one);
        const auto right_u = basis.powers(u,field,false);
        for (int sign=0; sign<2; ++sign) {
            const auto keys = basis.correlate(left[sign],right_u);
            for (int a=2;a<=n/2;++a)
                check(keys[a],1+2*(a-2)+sign,conjugates[sign][a],u);
        }
        for (const auto& group : groups) {
            const auto factor = MulMod(u,conjugates[group.sign_a<0][group.a],field);
            const auto right = basis.powers(factor,field,false);
            for (int sign=0; sign<2; ++sign) {
                const auto keys = basis.correlate(left[sign],right);
                for (auto [b,row] : group.shifts[sign])
                    check(keys[b],row,conjugates[sign][b],factor);
            }
        }
    }
    std::cout<<"reverse interval "<<first<<' '<<stop<<" comparisons "<<compared<<" survivors "<<survivors
             <<" full "<<full<<" exact "<<exact<<" controls "<<samples<<std::endl;
    if (compared!=1000827LL*(stop-first) || (planted && recovered!=1))
        throw std::runtime_error("incorrect range count or planted recovery");
}
}

int main(int argc, char** argv) {
    if (argc<3) return 1;
    signed_quotient_1229::Input input;
    if (!input.read(std::cin)) return 1;
    const std::string mode=argv[1];
    if (mode=="build") { build_cache(argv[2],input.taps,input.projection); return 0; }
    if (argc!=5 || (mode!="reverse" && mode!="reverse-control")) return 1;
    scan(argv[2],input.taps,input.projection,input.cofactor,binary(input.dense_mask),
         binary(input.sparse_root),std::stoi(argv[3]),std::stoi(argv[4]),mode=="reverse-control");
}
