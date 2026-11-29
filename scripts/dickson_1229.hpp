#pragma once

#include <NTL/GF2X.h>
#include <NTL/ZZ.h>

namespace dickson_1229 {
inline NTL::GF2X from_mask(const NTL::ZZ& mask) {
    NTL::GF2X result;
    for (long i = 0; i < NumBits(mask); ++i)
        if (bit(mask, i)) SetCoeff(result, i);
    return result;
}

inline NTL::GF2X dickson(const NTL::ZZ& exponent, const NTL::GF2X& t, const NTL::GF2XModulus& modulus) {
    NTL::GF2X current, following, odd;
    following = t;
    for (long i = NumBits(exponent) - 1; i >= 0; --i) {
        MulMod(odd, current, following, modulus);
        odd += t;
        if (bit(exponent, i)) {
            SqrMod(following, following, modulus);
            current = odd;
        } else {
            SqrMod(current, current, modulus);
            following = odd;
        }
    }
    return current;
}
}
