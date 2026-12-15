#pragma once
#include "projected_power_traces_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <filesystem>
#include <iostream>
#include <numeric>
#include <string>

namespace sparse_comparison_1229 {
using namespace projected_power_traces_1229;
using Word = std::uint64_t;
constexpr int sparse_limit = 2047;
constexpr int sparse_width = (sparse_limit+1)/2;
constexpr size_t block_rows = 2048, sparse_rows = 319583;

struct Entry {
    Word signature;
    std::uint32_t index;
};

// The last slot of projected is reserved for the control.
template<int factor_limit>
void compare(const std::vector<Record>& sparse, std::vector<GF2X>& projected,
             const char* signatures) {
    constexpr int factor_width = (factor_limit+1)/2;
    const size_t sources = projected.size()-1;
    if (projected.size() > UINT32_MAX/factor_width)
        throw std::runtime_error("too many signature rows");
    // Plant an inverse seventh power from the sparse bank as an exact positive control.
    const GF2X control_input=polynomial(sparse[0]);
    const GF2XModulus control_field(control_input);
    projected.back()=reverse(MinPolyMod(PowerXMod(7,control_field),control_field));
    std::vector<Entry> factors(projected.size()*factor_width);
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<projected.size();++i) {
        if (deg(projected[i])!=degree) throw std::runtime_error("trivial projection");
        SignedTraces traces(projected[i],factor_limit);
        for (int j=0;j<factor_width;++j) {
            size_t k=i*factor_width+j;
            factors[k]={traces.signature(2*j+1), static_cast<std::uint32_t>(k)};
        }
    }
    std::sort(factors.begin(),factors.end(),[](const Entry& a,const Entry& b){return a.signature<b.signature;});
    // Restrict binary search to one 16-bit prefix.
    std::vector<size_t> buckets(65537);
    for(const auto& item:factors) ++buckets[1+(item.signature>>48)];
    std::partial_sum(buckets.begin(),buckets.end(),buckets.begin());
    long candidates=0, controls=0, hits=0;
    for(size_t begin=0;begin<sparse_rows;begin+=block_rows) {
        const size_t count=std::min(block_rows,sparse_rows-begin);
        std::vector<Word> data(count*sparse_width);
        if(signatures) {
            auto path=std::filesystem::path(signatures)/("2047-"+std::to_string(begin)+".sig");
            std::ifstream input(path,std::ios::binary);
            input.read(reinterpret_cast<char*>(data.data()),data.size()*sizeof(Word));
            if(!input || input.peek()!=std::char_traits<char>::eof()) throw std::runtime_error("invalid signature block");
            // Reconstruct both boundary records independently of the cached input.
            for(size_t j: {size_t(0),count-1}) {
                SignedTraces checks(polynomial(sparse[begin+j]),sparse_limit);
                for(int h=0;h<sparse_width;++h)
                    if(checks.signature(2*h+1)!=data[j*sparse_width+h]) throw std::runtime_error("incorrect boundary record");
            }
        } else {
            #pragma omp parallel for schedule(dynamic,8)
            for(size_t j=0;j<count;++j) {
                SignedTraces traces(polynomial(sparse[begin+j]),sparse_limit);
                for(int h=0;h<sparse_width;++h) data[j*sparse_width+h]=traces.signature(2*h+1);
            }
        }
        #pragma omp parallel for schedule(static) reduction(+:candidates,controls,hits)
        for(size_t j=0;j<count;++j) {
            for(int h=0;h<sparse_width;++h) {
                const Word key=data[j*sparse_width+h];
                const auto p=key>>48;
                const auto end=factors.begin()+buckets[p+1];
                auto it=std::lower_bound(factors.begin()+buckets[p],end,key,
                                         [](const Entry& a, Word b){return a.signature<b;});
                for(;it!=end && it->signature==key;++it) {
                    const int a=2*(it->index%factor_width)+1,b=2*h+1;
                    const size_t source=it->index/factor_width;
                    if(std::gcd(a,b)>1) continue;
                    ++candidates;
                    if(!signed_conjugate(projected[source],a,polynomial(sparse[begin+j]),b)) continue;
                    if(source==sources) {
                        if(begin+j!=0 || a!=1 || b!=7) throw std::runtime_error("unexpected planted match");
                        ++controls;
                    } else {
                        ++hits;
                        #pragma omp critical
                        std::cout<<"match "<<source<<' '<<a<<' '<<(begin+j)<<' '<<b<<'\n';
                    }
                }
            }
        }
    }
    std::cout<<"factors "<<sources<<" sparse "<<sparse_rows<<" reduced candidates "<<candidates
             <<" control "<<controls<<" matches "<<hits<<'\n';
    if(controls!=1) throw std::runtime_error("missing planted match");
}
} // namespace sparse_comparison_1229
