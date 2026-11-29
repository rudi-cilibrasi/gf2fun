#pragma once
#include "pentanomial_1229_supports.hpp"
#include <algorithm>
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif

namespace pentanomial_1229 {
constexpr int words = (degree + 63) / 64;
constexpr int top_bits = degree % 64;
using Element = std::array<Word, words>;
using WideElement = std::array<Word, 2*words + 1>;

#if !defined(__PCLMUL__)
// Insert zeroes between adjacent bits of a 32-bit word.
inline Word spread(std::uint32_t bits) {
    Word v = bits;
    v = (v | (v << 16)) & 0x0000ffff0000ffffULL;
    v = (v | (v << 8))  & 0x00ff00ff00ff00ffULL;
    v = (v | (v << 4))  & 0x0f0f0f0f0f0f0f0fULL;
    v = (v | (v << 2))  & 0x3333333333333333ULL;
    return (v | (v << 1)) & 0x5555555555555555ULL;
}
#endif

class SparseModulus {
    std::array<int, 3> offsets, shifts, gaps;

    template<bool feedback>
    void reduce_to(Element &v, WideElement &buffer) const {
        for (int i = words-1; i >= 0; --i) {
            Word h = (buffer[i+words-1] >> top_bits) | (buffer[i+words] << (64-top_bits));
            // A tap within 63 places of the leading term can feed the current block.
            // Invert 1+U modulo T^64 using (1+U)(1+U^2)(1+U^4)... in characteristic two.
            if constexpr (feedback) {
                for (int scale = 1; scale*gaps[2] < 64; scale *= 2) {
                    Word correction = 0;
                    for (int gap : gaps)
                        if (scale*gap < 64) correction ^= h >> (scale*gap);
                    h ^= correction;
                }
            }
            // Replace h*X^(degree+64*i) by h*X^(64*i)*(1+X^a+X^b+X^c).
            // The high block is discarded and is never read in a later iteration.
            buffer[i] ^= h;
            for (int j = 0; j < 3; ++j) {
                buffer[i+offsets[j]] ^= h << shifts[j];
                if (shifts[j]) buffer[i+offsets[j]+1] ^= h >> (64-shifts[j]);
            }
        }
        std::copy_n(buffer.begin(), words, v.begin());
        v.back() &= (Word(1) << top_bits)-1;
    }

    // One exponent bit sends v to v^2 or X*v^2. Squared monomials have even degree.
    template<bool feedback>
    void step(Element &v, bool times_x) const {
        WideElement buffer{};
        for (int i = 0; i < words; ++i) {
#if defined(__PCLMUL__)
            const __m128i t = _mm_cvtsi64_si128(v[i]);
            __m128i square = _mm_clmulepi64_si128(t, t, 0);
            if (times_x) square = _mm_slli_epi64(square, 1);
            _mm_storeu_si128(reinterpret_cast<__m128i *>(buffer.data() + 2*i), square);
#else
            buffer[2*i] = spread(static_cast<std::uint32_t>(v[i])) << times_x;
            buffer[2*i+1] = spread(static_cast<std::uint32_t>(v[i] >> 32)) << times_x;
#endif
        }
        reduce_to<feedback>(v, buffer);
    }

    template<bool feedback>
    Element power_bits(const NTL::ZZ &exponent) const {
        Element v{1};
        for (int j = NTL::NumBits(exponent)-1; j >= 0; --j) step<feedback>(v, NTL::bit(exponent, j));
        return v;
    }
public:
    SparseModulus(int a, int b, int c)
        : offsets{a/64, b/64, c/64}, shifts{a%64, b%64, c%64}, gaps{degree-a, degree-b, degree-c} {}

    // Reduce a product of two canonical field elements. The scratch array
    // is consumed; its unused highest word must be zero.
    Element reduce(WideElement &buffer) const {
        Element result;
        if (gaps[2] < 64) reduce_to<true>(result, buffer);
        else reduce_to<false>(result, buffer);
        return result;
    }

    void square(Element &v) const {
        if (gaps[2] < 64) step<true>(v, false);
        else step<false>(v, false);
    }

    Element power(const NTL::ZZ &exponent) const {
        return gaps[2] < 64 ? power_bits<true>(exponent) : power_bits<false>(exponent);
    }

    bool irreducible() const {
        const Element x{2};
        Element v = x;
        if (gaps[2] < 64) {
            for (int j = 0; j < degree; ++j) step<true>(v, false);
        } else {
            for (int j = 0; j < degree; ++j) step<false>(v, false);
        }
        // Since 1229 is prime and all supports avoid 0 and 1 as roots,
        // a degree-1229 divisor of X^(2^1229)+X is irreducible.
        return v == x;
    }
};

} // namespace pentanomial_1229
