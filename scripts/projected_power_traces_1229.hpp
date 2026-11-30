#pragma once
#include <NTL/GF2X.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <vector>

namespace projected_power_traces_1229 {
using namespace NTL;
constexpr long degree = 1229, bits = 64;
using Record = std::array<unsigned char, 160>;

inline std::vector<Record> read_records(const char* name, size_t rows) {
    std::ifstream input(name, std::ios::binary | std::ios::ate);
    if (!input || input.tellg() != std::streamoff(rows*sizeof(Record)))
        throw std::runtime_error("incorrect projection file length");
    input.seekg(0);
    std::vector<Record> records(rows);
    input.read(reinterpret_cast<char*>(records.data()), rows*sizeof(Record));
    if (!input) throw std::runtime_error("incomplete projection file");
    return records;
}

inline GF2X polynomial(const Record& r) {
    auto f = GF2XFromBytes(r.data(), r.size());
    if (deg(f) != degree || !IsOne(ConstTerm(f))) throw std::runtime_error("invalid projected polynomial");
    return f;
}

class SignedTraces {
    std::vector<unsigned char> data;
public:
    SignedTraces(const GF2X& f, int maximum) {
        // The product has as its roots all conjugates of z and of 1/z.
        // Its logarithmic derivative at zero gives the signed power sums.
        const auto denominator = f*reverse(f);
        const long length = (2*bits-1)*maximum+1;
        const GF2X series = MulTrunc(LeftShift(diff(denominator),1), InvTrunc(denominator,length), length);
        data.resize((length+7)/8);
        BytesFromGF2X(data.data(), series, data.size());
    }
    int bit(long i) const { return (data[i/8] >> (i%8)) & 1; }
    uint64_t signature(int exponent) const {
        uint64_t key = 0;
        for (int j = 0, i = exponent; j < bits; ++j, i += 2*exponent)
            key |= uint64_t(bit(i)) << j;
        return key;
    }
};

inline void verify_traces(const GF2X& f, int maximum) {
    const GF2XModulus field(f);
    const SignedTraces sequence(f,maximum);
    for (int k : {1, 3, 127, maximum, 127*maximum}) {
        const auto x = PowerXMod(k,field);
        if (sequence.bit(k) != IsOne(TraceMod(x+InvMod(x,field),field)))
            throw std::runtime_error("signed trace differs from direct field power");
    }
}

inline bool signed_conjugate(const GF2X& f, int a, const GF2X& g, int b) {
    const GF2XModulus left(f), right(g);
    const GF2X x = MinPolyMod(PowerXMod(a,left),left), y = MinPolyMod(PowerXMod(b,right),right);
    return x == y || x == reverse(y);
}

}  // namespace projected_power_traces_1229
