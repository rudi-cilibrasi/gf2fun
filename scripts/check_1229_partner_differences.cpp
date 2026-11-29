// Replay projected differences of octic-partner offsets against sparse root powers.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include "projected_trace_cache_1229.hpp"
#include "partner_shift_traces_1229.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;
using sparse_traces_1229::Taps;
using sparse_traces_1229::pentanomial;
using projected_trace_cache_1229::Word;
using projected_trace_cache_1229::binary;
using projected_trace_cache_1229::signature;
using projected_trace_cache_1229::build_cache;

using projected_trace_cache_1229::Tag;
using projected_trace_cache_1229::signed_exponent;
using projected_trace_cache_1229::read_cache;

struct Match { Taps taps; int sparse_power, multiplier; };

std::vector<Match> matches(const GF2X& value, int limit, const GF2XModulus& field,
                           const NTL::vec_GF2& trace, const std::vector<Tag>& tags,
                           const std::vector<Taps>& supports, const ZZ& k, long& collisions) {
    std::vector<Match> exact;
    const auto powers = NTL::ProjectPowers(trace, 127*limit+1, value, field);
    for (int m = 1; m <= limit; m += 2) {
        const auto range = std::equal_range(tags.begin(), tags.end(), Tag{signature(powers, m), 0});
        for (auto it = range.first; it != range.second; ++it) {
            ++collisions;
            const auto taps = supports[it->index/8];
            const auto sparse = pentanomial(taps);
            const GF2XModulus sparse_field(sparse);
            int e = signed_exponent(it->index%8);
            auto root = NTL::PowerXMod(k*std::abs(e), sparse_field);
            if (e < 0) root = NTL::InvMod(root, sparse);
            const auto minimal = NTL::IrredPolyMod(root, sparse_field);
            if (NTL::IsZero(NTL::CompMod(minimal, NTL::PowerMod(value, m, field), field)))
                exact.push_back({taps, e, m});
        }
    }
    return exact;
}

struct ShiftControl { GF2X target; Taps taps; int exponent; };

void search_all_shifts(const GF2XModulus& field, const NTL::vec_GF2& trace,
                       const std::vector<GF2X>& projected, const std::vector<GF2X>& inverses,
                       const std::vector<ShiftControl>& controls, const std::vector<Tag>& tags,
                       const std::vector<Taps>& supports, const ZZ& k) {
    using namespace partner_shift_traces;
    const NormalBasis basis(field);
    const int count = projected.size();
    std::vector<Sequence> left(count), right(count+1);
    #pragma omp parallel for
    for (int i = 0; i < count; ++i) {
        left[i] = basis.powers(projected[i], field, true);
        right[i] = basis.powers(inverses[i], field, false);
    }
    const auto octic_inverse = NTL::InvMod(NTL::PowerMod(binary(NTL::to_ZZ(0x15f)),k,field),field.val());
    right[count] = basis.powers(octic_inverse, field, false);
    std::vector<Word> prefix(Word(1)<<26);
    for (const auto& tag : tags) {
        const auto key = std::uint32_t(tag.bits);
        prefix[key>>6] |= Word(1) << (key&63);
    }

    // Plant each control in a nonconstant ratio at a prescribed shift.
    // Reversing its pair must recover the inverse target up to conjugacy.
    for (int index = 0; index < int(controls.size()); ++index) {
        const auto& control = controls[index];
        const int shift = (index*613)%n, j = 1+index;
        auto planted = NTL::MulMod(control.target, projected[j], field);
        for (int t = 0; t < (n-shift)%n; ++t) NTL::SqrMod(planted, planted, field);
        const auto keys = basis.correlate(basis.powers(planted,field,true),right[j]);
        const auto reciprocal = NTL::InvMod(planted,field.val());
        const auto reversed = basis.correlate(left[j],basis.powers(reciprocal,field,false));
        for (int reverse = 0; reverse < 2; ++reverse) {
            auto value = reverse ? projected[j] : planted;
            const int t = reverse ? (n-shift)%n : shift;
            for (int z = 0; z < t; ++z) NTL::SqrMod(value,value,field);
            value = NTL::MulMod(value,reverse ? reciprocal : inverses[j],field);
            auto bits = signature(NTL::ProjectPowers(trace,128,value,field),1);
            long collisions = 0;
            auto hits = matches(value,1,field,trace,tags,supports,k,collisions);
            if ((reverse ? reversed[t] : keys[t]) != std::uint32_t(bits) || hits.size() != 1
                    || hits[0].taps != control.taps || hits[0].sparse_power != (reverse ? -1 : 1)*control.exponent)
                throw std::runtime_error("failed a planted all-shift control");
        }
    }
    std::cout << "Recovered 19 planted shifted ratios in both orientations and verified the normal-basis rank.\n";
    // Projected offsets are ordered by residue with the zero residue first.
    if (!NTL::IsOne(projected.front())) throw std::runtime_error("expected the zero offset first");
    for (bool use_octic : {false, true}) {
        long tested = 0, survivors = 0, full = 0, exact = 0, direct = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:tested,survivors,full,exact,direct)
        for (int i = 1; i < count; ++i) {
            std::array<GF2X,n> conjugates;
            conjugates[0] = projected[i];
            for (int t = 1; t < n; ++t) NTL::SqrMod(conjugates[t],conjugates[t-1],field);
            for (int j = use_octic ? count : 0; j < (use_octic ? count+1 : i); ++j) {
                auto keys = basis.correlate(left[i],right[j]);
                tested += n;
                for (int t = 0; t < n; ++t) {
                    auto key = keys[t];
                    bool survives = (prefix[key>>6] >> (key&63)) & 1;
                    bool sample = i%67 == 1 && (j == i/2 || use_octic)
                                  && (t == 0 || t == 1 || t == 31 || t == 483 || t == 614 || t == 1228);
                    if (!survives && !sample) continue;
                    const auto value = NTL::MulMod(conjugates[t],use_octic ? octic_inverse : inverses[j],field);
                    auto bits = signature(NTL::ProjectPowers(trace,128,value,field),1);
                    if (std::uint32_t(bits) != key) throw std::runtime_error("direct and normal-basis traces disagree");
                    direct += sample;
                    if (!survives) continue;
                    ++survivors;
                    if (!std::binary_search(tags.begin(),tags.end(),Tag{bits,0})) continue;
                    const auto found = matches(value,1,field,trace,tags,supports,k,full);
                    exact += found.size();
                    for (const auto& hit : found) {
                        #pragma omp critical
                        std::cout << "All-shift match: offset index " << i << ", denominator index " << j
                                  << ", shift " << t << ", sparse taps " << hit.taps[0] << ' ' << hit.taps[1]
                                  << ' ' << hit.taps[2] << ", signed sparse power " << hit.sparse_power << '\n';
                    }
                }
            }
        }
        std::cout << (use_octic ? "Octic denominators" : "Offset differences") << ", all 1229 shifts, "
                  << tested << " signatures, " << survivors << " 32-bit survivors, " << full << " 64-bit matches, "
                  << exact << " exact orbit matches, " << direct << " direct shift checks.\n";
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    const std::string mode = argv[1];
    ZZ k;
    int n;
    std::cin >> k >> n;
    if (n != 319583 || k <= 0) return 1;
    std::vector<Taps> supports(n);
    for (auto& t : supports) std::cin >> t[0] >> t[1] >> t[2];
    if (!std::cin) return 1;
    if (mode == "build") { build_cache(argv[2], supports, k); return 0; }
    if (mode != "compare" && mode != "all-shifts") return 1;
    const auto tags = read_cache(argv[2], n);
    ZZ dense, c;
    int count;
    std::cin >> dense >> c >> count;
    if (count < 2 || c < 2) return 1;
    const auto modulus = binary(dense);
    const GF2XModulus field(modulus);
    const auto trace = NTL::TraceVec(modulus);
    std::vector<ZZ> offsets(count);
    std::vector<ZZ> masks(count);
    for (int i = 0; i < count; ++i) std::cin >> masks[i] >> offsets[i];
    std::array<ZZ,4> primes;
    for (auto& p : primes) std::cin >> p;
    if (!std::cin) return 1;
    std::vector<GF2X> projected(count), inverses(count);
    #pragma omp parallel for
    for (int i = 0; i < count; ++i) {
        projected[i] = NTL::PowerXMod(k*offsets[i], field);
        inverses[i] = NTL::InvMod(projected[i], modulus);
    }

    int controls;
    std::cin >> controls;
    const auto twist = NTL::PowerXMod(c, field);
    if (controls != 19 || NTL::IsOne(twist) || !NTL::IsOne(NTL::PowerMod(twist,k,field))) return 1;
    std::vector<ShiftControl> shift_controls;
    for (int i = 0; i < controls; ++i) {
        ZZ mask;
        Taps t;
        int e;
        std::cin >> mask >> t[0] >> t[1] >> t[2] >> e;
        auto root = NTL::PowerMod(binary(mask), std::abs(e), field);
        auto value = NTL::PowerMod(NTL::MulMod(root, twist, field), k, field);
        for (int j = 0; j < 17; ++j) NTL::SqrMod(value, value, field);
        shift_controls.push_back({value, t, e});
        long collisions = 0;
        auto found = matches(value, 1, field, trace, tags, supports, k, collisions);
        if (found.size() != 1 || found[0].taps != t || found[0].sparse_power != e)
            throw std::runtime_error("failed to recover a prescribed projected pencil root");
    }
    std::cout << "Recovered all " << controls << " projected pencil controls.\n";
    if (mode == "all-shifts") {
        search_all_shifts(field, trace, projected, inverses, shift_controls, tags, supports, k);
        return 0;
    }
    int jobs;
    std::cin >> jobs;
    for (int job = 0; job < jobs; ++job) {
        int frobenius, limit;
        std::cin >> frobenius >> limit;
        if (!std::cin || frobenius < 0 || frobenius >= 1229 || limit < 1 || !(limit%2)) return 1;
        long tested = 0, collisions = 0, exact = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:tested,collisions,exact)
        for (int i = 0; i < count; ++i) {
            GF2X left = projected[i];
            for (int s = 0; s < frobenius; ++s) NTL::SqrMod(left, left, field);
            for (int j = 0; j < (frobenius ? count : i); ++j) {
                if (i == j) continue;
                const auto value = NTL::MulMod(left, inverses[j], field);
                const auto found = matches(value, limit, field, trace, tags, supports, k, collisions);
                tested += (limit+1)/2;
                exact += found.size();
                for (const auto& hit : found) {
                    ZZ exponent = ((offsets[i]<<frobenius)-offsets[j])*hit.multiplier;
                    const GF2XModulus sparse(pentanomial(hit.taps));
                    bool known_tests = true;
                    for (const auto& p : primes)
                        if (NTL::IsOne(NTL::PowerXMod((k*c)/p,sparse))) known_tests = false;
                    #pragma omp critical
                    std::cout << "Match at offsets " << i << ' ' << j << ", multiplier " << hit.multiplier
                              << ", taps " << hit.taps[0] << ' ' << hit.taps[1] << ' ' << hit.taps[2]
                              << ", sparse power " << hit.sparse_power << ", gcd with C " << NTL::GCD(exponent,c)
                              << ", passed known tests " << known_tests << '\n';
                }
            }
        }
        std::cout << "Frobenius " << frobenius << ", odd multiples through " << limit << ", " << tested
                  << " signatures, " << collisions << " trace matches, " << exact << " exact orbit matches.\n";
    }
    int individual_limit;
    std::cin >> individual_limit;
    if (individual_limit != 0 && individual_limit != 1229) return 1;
    if (individual_limit) {
        for (bool use_offset : {false, true}) {
            long tested = 0, collisions = 0, exact = 0;
            #pragma omp parallel for schedule(dynamic,1) reduction(+:tested,collisions,exact)
            for (int i = 0; i < count; ++i) {
                if (use_offset && NTL::IsZero(offsets[i])) continue;
                const auto value = use_offset ? projected[i]
                    : NTL::PowerMod(binary(masks[i]) % modulus, k, field);
                const auto found = matches(value, individual_limit, field, trace, tags, supports, k, collisions);
                tested += (individual_limit+1)/2;
                exact += found.size();
                for (const auto& hit : found) {
                    #pragma omp critical
                    {
                        std::cout << "Individual match for mask " << masks[i] << ", multiplier "
                                  << hit.multiplier << ", taps " << hit.taps[0] << ' ' << hit.taps[1]
                                  << ' ' << hit.taps[2] << ", sparse power " << hit.sparse_power;
                        if (use_offset) std::cout << ", gcd with C " << NTL::GCD(offsets[i]*hit.multiplier,c);
                        std::cout << '\n';
                    }
                }
            }
            std::cout << (use_offset ? "Individual nonzero offsets" : "Individual field values")
                      << ", odd multiples through " << individual_limit << ", " << tested
                      << " signatures, " << collisions << " trace matches, " << exact << " exact orbit matches.\n";
        }
    }
    return std::cin ? 0 : 1;
}
