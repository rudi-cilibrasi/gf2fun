// Build with the same NTL, GMP and OpenMP flags as the included orbit backend.
#define QUATERNARY_TWO_FACTOR_LIBRARY
#include "check_1229_quaternary_two_factor_search.cpp"

namespace {
using SignedValues = std::array<CyclicValue, 2>;
using Moments = std::array<SignedValues, 64>;
constexpr long first_moment = 1949;

// Z^k + Z^(-k), 1 <= k <= 1229, is self-dual for the binary field trace.
int trace_product(const CyclicValue &a, const CyclicValue &b) {
    Word parity = (a[n / 64] & b[n / 64]) & ((Word(1) << (n % 64 + 1)) - 1);
    for (int j = 0; j < n / 64; ++j)
        parity ^= a[j] & b[j];
    return __builtin_parityll(parity);
}

Moments moments(const SignedValues &input, const GF2XModulus &field) {
    Moments powers;
    for (int sign = 0; sign < 2; ++sign) {
        auto v = as_polynomial(input[sign]) % field;
        auto step = SqrMod(v, field);
        auto current = PowerMod(v, first_moment, field);
        for (size_t k = 0; k < powers.size(); ++k) {
            powers[k][sign] = canonical(current);
            if (k + 1 < powers.size())
                MulMod(current, current, step, field);
        }
    }
    return powers;
}

// Independent check on the first few pairs by multiplying in the full field.
Word direct_key(const Moments &a, const Moments &b, const GF2XModulus &field) {
    Word key = 0;
    const auto one = canonical(GF2X(1));
    for (size_t k = 0; k < a.size(); ++k) {
        auto left = MulMod(as_polynomial(a[k][0]) % field, as_polynomial(b[k][0]) % field, field);
        auto right = MulMod(as_polynomial(a[k][1]) % field, as_polynomial(b[k][1]) % field, field);
        key |= Word(trace_product(canonical(left + right), one)) << k;
    }
    return key;
}
}

int main(int argc, char **argv) {
    if (argc != 4)
        throw std::invalid_argument("expected signed elements, shifts and output filename");
    std::ifstream in(argv[1], std::ios::binary | std::ios::ate), shifts(argv[2]);
    if (!in || !shifts || in.tellg() <= 0 || size_t(in.tellg()) % sizeof(SignedValues))
        throw std::runtime_error("missing inputs or malformed signed element file");
    std::vector<SignedValues> base(size_t(in.tellg()) / sizeof(SignedValues));
    in.seekg(0);
    if (!in.read(reinterpret_cast<char *>(base.data()), base.size() * sizeof(SignedValues)))
        throw std::runtime_error("short signed input");
    GF2XModulus field(cyclotomic);
    const auto anchor = as_polynomial(base[0][0]) % field;
    std::vector<Moments> fixed;
    long t;
    while (shifts >> t) {
        auto a = PowerMod(anchor, t, field);
        auto b = InvMod(a, cyclotomic);
        fixed.push_back(moments({canonical(a), canonical(b)}, field));
    }
    if (fixed.empty() || !shifts.eof())
        throw std::runtime_error("invalid shift list");
    std::vector<Word> out(base.size() * fixed.size());
#pragma omp parallel
    {
        GF2XModulus mod(cyclotomic);
#pragma omp for schedule(dynamic, 12)
        for (size_t j = 0; j < base.size(); ++j) {
            const auto values = moments(base[j], mod);
            for (size_t h = 0; h < fixed.size(); ++h) {
                Word key = 0;
                for (size_t k = 0; k < values.size(); ++k) {
                    const int bit = trace_product(values[k][0], fixed[h][k][0])
                                    ^ trace_product(values[k][1], fixed[h][k][1]);
                    key |= Word(bit) << k;
                }
                if (j < 4 && h < 4 && direct_key(values, fixed[h], mod) != key)
                    throw std::logic_error("bilinear trace disagrees with field multiplication");
                out[fixed.size() * j + h] = key;
            }
        }
    }
    std::ofstream result(argv[3], std::ios::binary);
    if (!result.write(reinterpret_cast<const char *>(out.data()), out.size() * sizeof(Word)))
        throw std::runtime_error("cannot write trace fingerprints");
}
