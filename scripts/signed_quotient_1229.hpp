#pragma once

#include "projected_trace_cache_1229.hpp"
#include "signed_digits_1229.hpp"
#include <NTL/mat_GF2.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <istream>
#include <stdexcept>
#include <vector>

namespace signed_quotient_1229 {
using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;
using projected_trace_cache_1229::Tag;
using projected_trace_cache_1229::Taps;
using projected_trace_cache_1229::Word;

inline ZZ signed_value(const signed_digits_1229::Digits& d) {
    return 1 + d.sign_a*NTL::power2_ZZ(d.a) + d.sign_b*NTL::power2_ZZ(d.b);
}

class FixedBase {
    static constexpr int width = 9;
    std::vector<std::array<GF2X,1<<width>> windows;
public:
    FixedBase(GF2X place, int bits, const GF2XModulus& field) : windows((bits+width-1)/width) {
        for (auto& row : windows) {
            row[0] = GF2X(1);
            for (int i=1; i<(1<<width); ++i) row[i] = MulMod(row[i-1],place,field);
            place = MulMod(row.back(),place,field);
        }
    }

    GF2X power(const ZZ& exponent, const GF2XModulus& field) const {
        GF2X result(1);
        for (std::size_t j=0; j<windows.size(); ++j) {
            int word = 0;
            for (int i=0; i<width; ++i) word |= bit(exponent,width*j+i)<<i;
            if (word) MulMod(result,result,windows[j][word],field);
        }
        return result;
    }
};

inline GF2X transport(const GF2X& dense, const GF2X& sparse_root, const GF2XModulus& sparse) {
    const GF2XModulus field(dense);
    if (!IsZero(CompMod(sparse.val(),sparse_root,field))) throw std::runtime_error("invalid sparse coordinate");
    constexpr int n = signed_digits_1229::n;
    NTL::mat_GF2 powers, inverse;
    powers.SetDims(n,n);
    GF2X w(1), x;
    SetX(x);
    for (int j=0; j<n; ++j) {
        powers[j] = VectorCopy(w,n);
        w = MulMod(w,sparse_root,field);
    }
    NTL::GF2 determinant;
    inv(determinant,inverse,powers);
    if (IsZero(determinant)) throw std::runtime_error("singular change of field basis");
    auto generator = to_GF2X(VectorCopy(x,n)*inverse);
    if (!IsZero(CompMod(dense,generator,sparse)) || CompMod(sparse_root,generator,sparse)!=x)
        throw std::runtime_error("invalid generator transport");
    return generator;
}

class SparsePowerIndex {
    std::vector<Tag> tags;
    std::vector<Word> prefixes;
public:
    SparsePowerIndex(const char* path, std::size_t count)
        : tags(projected_trace_cache_1229::read_cache(path,count)), prefixes(std::size_t(1)<<26) {
        for (const auto& tag : tags) {
            const std::uint32_t key = tag.bits;
            prefixes[key>>6] |= Word(1) << (key&63);
        }
    }

    bool has_prefix(std::uint32_t key) const {
        return prefixes[key>>6] & (Word(1) << (key&63));
    }

    auto matches(Word bits) const {
        return std::equal_range(tags.begin(),tags.end(),Tag{bits,0});
    }
};

inline bool is_sparse_conjugate(const GF2X& value, const GF2XModulus& field,
                                const Taps& taps, int power, const ZZ& projection) {
    const GF2XModulus sparse(projected_trace_cache_1229::pentanomial(taps));
    auto target = PowerXMod(projection*std::abs(power),sparse);
    if (power<0) target = InvMod(target,sparse.val());
    return IsZero(CompMod(IrredPolyMod(target,sparse),value,field));
}

struct Input {
    ZZ projection, cofactor, dense_mask, sparse_root;
    std::vector<Taps> taps;

    bool read(std::istream& stream) {
        int count;
        if (!(stream >> projection >> cofactor >> dense_mask >> sparse_root >> count) ||
            count!=319583 || projection*cofactor!=NTL::power2_ZZ(signed_digits_1229::n)-1) return false;
        taps.resize(count);
        for (auto& t : taps) stream >> t[0] >> t[1] >> t[2];
        return bool(stream);
    }
};
} // namespace signed_quotient_1229
