#pragma once

#include <NTL/GF2X.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif

namespace sparse_traces_1229 {
using Word = std::uint64_t;
using Taps = std::array<int, 3>;
constexpr int degree = 1229;

inline Taps reciprocal(Taps t) { return {degree - t[2], degree - t[1], degree - t[0]}; }

inline NTL::GF2X pentanomial(Taps taps) {
    NTL::GF2X f;
    NTL::SetCoeff(f, 0);
    NTL::SetCoeff(f, degree);
    for (int d : taps) NTL::SetCoeff(f, d);
    return f;
}

inline Word low_product(Word a, Word b) {
#ifdef __PCLMUL__
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0));
#else
    Word result = 0;
    for (; b; b &= b - 1) result ^= a << __builtin_ctzll(b);
    return result;
#endif
}

// If Q is the reciprocal of f, TQ'/Q has coefficients Tr(alpha^j), j > 0.
// Past word n its denominator Q(T^64) gives a recurrence at whole-word offsets.
class Traces {
    static constexpr int padding = degree / 64 + 2;
    const std::array<int, 4> delays;
    std::array<Word, padding> numerator{};
    Word inverse = 1;
    std::vector<Word> words = std::vector<Word>(padding);

public:
    explicit Traces(Taps q) : delays{q[0], q[1], q[2], degree} {
        Word low = 1;
        for (int d : delays) {
            if (d < 64) low |= Word(1) << d;
            if (d % 2) numerator[d / 64] |= Word(1) << (d % 64);
        }
        Word residue = low;
        for (int i = 1; i < 64; ++i)
            if ((residue >> i) & 1) {
                inverse ^= Word(1) << i;
                residue ^= low << i;
            }
    }

    void extend(int last) {
        const int begin = int(words.size()) - padding;
        const int end = last / 64 + 1;
        if (end <= begin) return;
        words.resize(padding + end);
        Word* w = words.data() + padding;
        for (int k = begin; k < std::min(end, degree + 1); ++k) {
            Word value = k < padding ? numerator[k] : 0;
            for (int d : delays) {
                const int blocks = d / 64, bits = d % 64;
                if (bits) value ^= w[k - blocks - 1] >> (64 - bits);
                if (blocks) value ^= w[k - blocks] << bits;
            }
            w[k] = inverse == 1 ? value : low_product(value, inverse);
        }
        for (int k = std::max(begin, degree + 1); k < end; ++k)
            w[k] = w[k - delays[0]] ^ w[k - delays[1]] ^ w[k - delays[2]] ^ w[k - degree];
    }

    // The generating series starts at j=1. Tr(1)=1 in this odd degree.
    std::vector<Word> including_zero(int length) {
        if (length <= 0 || length % 64 != 0)
            throw std::invalid_argument("expected a positive whole number of trace words");
        extend(length-1);
        std::vector<Word> result(words.begin()+padding, words.begin()+padding+length/64);
        result[0] |= 1;
        return result;
    }

    Word bit(int j) const { return (words[padding + j / 64] >> (j % 64)) & 1; }

    template<int count>
    Word sample(int start, int stride) const {
        Word result = 0;
        for (int i = 0; i < count; ++i, start += stride) result |= bit(start) << i;
        return result;
    }
};

}  // namespace sparse_traces_1229
