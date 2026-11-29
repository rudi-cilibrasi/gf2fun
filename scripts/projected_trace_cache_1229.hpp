#pragma once

#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include "power_traces_1229.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace projected_trace_cache_1229 {
using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;
using sparse_traces_1229::Taps;
using sparse_traces_1229::pentanomial;
using Word = std::uint64_t;

inline GF2X binary(const ZZ& mask) {
    GF2X result;
    for (int i = 0; i < NTL::NumBits(mask); ++i)
        if (NTL::bit(mask, i)) NTL::SetCoeff(result, i);
    return result;
}

inline Word signature(const NTL::vec_GF2& traces, int exponent) {
    Word result = 0;
    for (int i = 0; i < 64; ++i)
        if (NTL::IsOne(traces[(2*i+1)*exponent])) result |= Word(1) << i;
    return result;
}

inline void build_cache(const std::string& path, const std::vector<Taps>& supports, const ZZ& k) {
    std::vector<std::array<Word, 8>> records(supports.size());
    #pragma omp parallel for schedule(dynamic,64)
    for (int i = 0; i < int(supports.size()); ++i) {
        const auto sparse = pentanomial(supports[i]);
        const GF2XModulus field(sparse);
        const auto trace = NTL::TraceVec(sparse);
        auto root = NTL::PowerXMod(k, field);
        for (int sign = 0; sign < 2; ++sign) {
            if (sign) root = NTL::InvMod(root, sparse);
            auto powers = NTL::ProjectPowers(trace, 127*7+1, root, field);
            for (int j = 0; j < 4; ++j) records[i][sign*4+j] = signature(powers, 2*j+1);
        }
    }
    std::ofstream file(path, std::ios::binary);
    for (const auto& row : records)
        for (Word w : row)
            for (int byte = 0; byte < 8; ++byte) file.put(static_cast<char>(w >> (8*byte)));
    file.close();
    if (!file) throw std::runtime_error("could not write trace cache");
}

struct Tag {
    Word bits;
    int index;
    bool operator<(const Tag& other) const { return bits < other.bits; }
};

inline int signed_exponent(int slot) { return (1+2*(slot%4))*(slot < 4 ? 1 : -1); }

inline std::vector<Tag> read_cache(const std::string& path, int count) {
    std::ifstream file(path, std::ios::binary);
    std::vector<Tag> tags(count*8);
    for (int i = 0; i < int(tags.size()); ++i) {
        Word bits = 0;
        for (int byte = 0; byte < 8; ++byte) {
            const int ch = file.get();
            if (ch < 0) throw std::runtime_error("incomplete trace cache");
            bits |= Word(ch) << (8*byte);
        }
        tags[i] = {bits, i};
    }
    if (file.peek() != EOF) throw std::runtime_error("unexpected bytes in trace cache");
    std::sort(tags.begin(), tags.end());
    return tags;
}

} // namespace projected_trace_cache_1229
