// Compare (g^K)^e with every projected sparse root for all four signed digits.
#include "partner_shift_traces_1229.hpp"
#include "signed_quotient_1229.hpp"
#include <iostream>
#include <string>

namespace {
using namespace NTL;
using namespace signed_quotient_1229;
using namespace projected_trace_cache_1229;
using partner_shift_traces::NormalBasis;
using partner_shift_traces::Sequence;
constexpr int degree = 1229;

struct Entry {
    Sequence left, positive, negative;
    GF2X value, inverse;
};

void scan(const Input& input, const char* cache, bool control) {
    const SparsePowerIndex index(cache, input.taps.size());
    const GF2XModulus field(pentanomial({2,6,15}));
    const auto generator = transport(binary(input.dense_mask), binary(input.sparse_root), field);
    const NormalBasis basis(field, true);
    const auto trace = TraceVec(field.val());
    const auto rows = signed_digits_1229::representatives(2);
    const int ia = 11, ib = 24, shift = 103;
    const ZZ example = signed_value(rows[ia])*power2_ZZ(shift) + signed_value(rows[ib]);
    GF2X anchor = PowerMod(generator, input.projection, field);
    if (control)
        anchor = PowerXMod(input.projection * ((3*InvMod(example % input.cofactor,
                                                         input.cofactor)) % input.cofactor), field);

    std::vector<Entry> table;
    for (const auto& row : rows) {
        GF2X value = PowerMod(anchor, signed_value(row) % input.cofactor, field);
        GF2X inverse = InvMod(value, field.val());
        table.push_back({basis.powers(value,field,true), basis.powers(value,field,false),
                         basis.powers(inverse,field,false), value, inverse});
    }
    long long compared = 0, retained = 0, full = 0, exact = 0, planted = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:compared,retained,full,exact,planted)
    for (int a = 0; a < int(table.size()); ++a) {
        if (control && a != ia) continue;
        for (int b = a; b < int(table.size()); ++b) {
            if (control && b != ib) continue;
            for (int sign : {1, -1}) {
                const auto& right = sign > 0 ? table[b].positive : table[b].negative;
                auto keys = basis.correlate(table[a].left, right);
                for (int t = 0; t < degree; ++t) {
                    ++compared;
                    bool candidate = index.has_prefix(keys[t]);
                    bool sample = (a%211 == 0 && b%73 == 0 && t == shift);
                    if (!candidate && !sample) continue;
                    GF2X w = basis.conjugate(table[a].left[0], t);
                    MulMod(w, w, sign > 0 ? table[b].value : table[b].inverse, field);
                    if (sample) {
                        ZZ exponent = signed_value(rows[a])*power2_ZZ(t) + sign*signed_value(rows[b]);
                        if (w != PowerMod(anchor, exponent % input.cofactor, field))
                            throw std::logic_error("direct signed power differs");
                    }
                    auto bits = signature(ProjectPowers(trace,128,w,field),1);
                    if (std::uint32_t(bits) != keys[t]) throw std::logic_error("incorrect correlation");
                    if (!candidate) continue;
                    ++retained;
                    auto range = index.matches(bits);
                    for (auto it = range.first; it != range.second; ++it) {
                        ++full;
                        auto taps = input.taps[it->index/8];
                        int m = signed_exponent(it->index%8);
                        if (!is_sparse_conjugate(w,field,taps,m,input.projection)) continue;
                        ++exact;
                        if (control && a == ia && b == ib && t == shift && sign == 1 &&
                            m == 3 && taps == Taps{2,6,15}) ++planted;
                        #pragma omp critical
                        std::cout << "match " << a << ' ' << b << ' ' << t << ' ' << sign
                                  << ' ' << m << ' ' << taps[0] << ' ' << taps[1] << ' ' << taps[2] << '\n';
                    }
                }
            }
        }
    }
    long long expected = control ? 2LL*degree : 1LL*rows.size()*(rows.size()+1)*degree;
    if (compared != expected || (control && planted != 1))
        throw std::logic_error("incomplete four-digit search or missing control");
    if (!control && (full != 0 || retained != 1105590))
        throw std::logic_error("production trace matches differ from the recorded census");
    std::cout << "comparisons " << compared << " retained " << retained << " full " << full
              << " field_matches " << exact << " planted " << planted << '\n';
}
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    Input input;
    if (!input.read(std::cin)) return 2;
    std::string mode(argv[1]);
    if (mode == "build") build_cache(argv[2], input.taps, input.projection);
    else if (mode == "control" || mode == "scan") scan(input, argv[2], mode == "control");
    else return 2;
}
