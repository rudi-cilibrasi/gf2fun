// Compare powers of the cofactor projections up to binary Frobenius and inversion.
// The three fixed-width inputs are minimal polynomials in the published row order.
#include <NTL/GF2X.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#include "projected_power_traces_1229.hpp"

namespace {
using namespace projected_power_traces_1229;
constexpr unsigned bucket_bits = 18;

struct Entry {
    uint64_t signature;
    uint32_t index;
};
struct Match {
    uint32_t source, target;
    int a, b;
};

void scan(const std::vector<Record>& sources, std::vector<Record>& refs, int A, int B) {
    for (size_t i : {size_t(0),sources.size()/2,sources.size()-1}) verify_traces(polynomial(sources[i]),A);
    for (size_t i : {size_t(0),refs.size()/2,refs.size()-1}) verify_traces(polynomial(refs[i]),B);
    const GF2XModulus control_field(polynomial(sources[0]));
    // A conjugate of the inverse seventh power tests every stage of the lookup.
    auto control = MinPolyMod(InvMod(PowerXMod(28,control_field),control_field),control_field);
    refs.emplace_back();
    BytesFromGF2X(refs.back().data(),control,refs.back().size());
    const size_t width = (B+1)/2;
    std::vector<Entry> table(refs.size()*width);
    if (table.size() > UINT32_MAX) throw std::runtime_error("reference table is too large");
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i = 0; i < refs.size(); ++i) {
        SignedTraces seq(polynomial(refs[i]),B);
        for (int b = 1; b <= B; b += 2) {
            size_t index = i*width+b/2;
            table[index] = {seq.signature(b),uint32_t(index)};
        }
    }
    std::sort(table.begin(),table.end(),[](const Entry& a,const Entry& b){return a.signature < b.signature;});
    std::vector<size_t> buckets((1<<bucket_bits)+1);
    for (const auto& row : table) ++buckets[1+(row.signature >> (64-bucket_bits))];
    std::partial_sum(buckets.begin(),buckets.end(),buckets.begin());
    std::cerr << "indexed " << table.size()-width << " reference powers\n";
    std::vector<Match> matches;
    size_t candidates = 0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:candidates)
    for (size_t i = 0; i < sources.size(); ++i) {
        const GF2X f = polynomial(sources[i]);
        SignedTraces seq(f,A);
        for (int a = 1; a <= A; a += 2) {
            const uint64_t key = seq.signature(a);
            const size_t bucket = key >> (64-bucket_bits);
            auto end = table.begin()+buckets[bucket+1];
            auto it = std::lower_bound(table.begin()+buckets[bucket],end,key,
                                       [](const Entry& row,uint64_t target){return row.signature < target;});
            for (; it!=end && it->signature==key; ++it) {
                const uint32_t target = it->index/width;
                const int b = 2*(it->index%width)+1;
                if (std::gcd(a,b) != 1) continue;
                ++candidates;
                if (signed_conjugate(f,a,polynomial(refs[target]),b)) {
                    #pragma omp critical
                    matches.push_back({uint32_t(i),target,a,b});
                }
            }
        }
    }
    bool planted = false;
    size_t genuine = 0;
    for (auto row : matches) {
        if (row.target==refs.size()-1) {
            if (row.source==0 && row.a==7 && row.b==1) planted = true;
        } else {
            std::cout << "match " << row.source << ' ' << row.a << ' ' << row.target << ' ' << row.b << '\n';
            ++genuine;
        }
    }
    if (!planted) throw std::runtime_error("lost the planted signed power");
    std::cout << "source powers " << sources.size()*((A+1)/2) << " reference powers " << (refs.size()-1)*width
              << " reduced trace candidates " << candidates << " exact matches " << genuine << " control passed\n";
}
}
int main(int argc,char** argv) {
    if (argc!=6) throw std::invalid_argument("expected sparse linear cubic A B, or a named catalogue followed by sparse, catalogue, A, B");
    int A=std::stoi(argv[4]), B=std::stoi(argv[5]);
    if (A<7 || B<1 || !(A%2) || !(B%2) || A>65535 || B>65535) throw std::invalid_argument("invalid bounds");
    const bool quartics = std::string(argv[1]) == "--quartics";
    const bool compacts = std::string(argv[1]) == "--real-compacts";
    const bool root_lines = std::string(argv[1]) == "--quartic-root-lines";
    const bool one_bank = quartics || compacts || root_lines;
    auto sparse=read_records(argv[one_bank ? 2 : 1],319583);
    const size_t reference_count = compacts ? 937485 : ((quartics || root_lines) ? 262144 : 524800);
    auto refs=read_records(argv[one_bank ? 3 : 2],reference_count);
    if (!one_bank) {
        auto cubic=read_records(argv[3],349867);
        refs.insert(refs.end(),cubic.begin(),cubic.end());
    }
    scan(sparse,refs,A,B);
}
