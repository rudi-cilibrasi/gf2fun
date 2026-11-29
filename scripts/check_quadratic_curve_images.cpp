// Search binary rational functions of height at most ten in a degree-1229 parameter.
// Compile with c++ -O3 -march=native -std=c++17 and link NTL.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using namespace NTL;
using Word = std::uint64_t;
constexpr long degree = 1229, height = 10, trace_count = 32;
constexpr int polynomial_count = 2 << height;
constexpr int word_count = (height*(2*trace_count-1))/64+1;
using Coefficients = std::array<Word, word_count>;
using TraceRow = std::array<Coefficients, trace_count>;

GF2X polynomial(const ZZ& value) {
    std::vector<unsigned char> bytes(NumBytes(value));
    BytesFromZZ(bytes.data(), value, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

unsigned binary_gcd(unsigned a, unsigned b) {
    while (b) {
        while (a && a >= b) a ^= b << (__builtin_clz(b)-__builtin_clz(a));
        std::swap(a, b);
    }
    return a;
}

struct Prefixes {
    std::array<bool, 1<<10> ten{};
    std::vector<bool> sixteen = std::vector<bool>(1<<16);
    std::vector<bool> twenty_three = std::vector<bool>(1<<23);
    std::unordered_set<std::uint32_t> complete;

    void add(std::uint32_t key) {
        ten[key & 1023] = true;
        sixteen[key & 65535] = true;
        twenty_three[key & 8388607] = true;
        complete.insert(key);
    }

    bool accepts(const TraceRow& powers, const TraceRow& dual) const {
        std::uint32_t key = 0;
        for (int k = 0; k < trace_count; ++k) {
            Word product = 0;
            for (int j = 0; j <= height*(2*k+1)/64; ++j)
                product ^= powers[k][j] & dual[k][j];
            key |= std::uint32_t(__builtin_parityll(product)) << k;
            if ((k == 9 && !ten[key]) || (k == 15 && !sixteen[key]) ||
                (k == 22 && !twenty_three[key])) return false;
        }
        return complete.count(key);
    }
};

void search(int id, const GF2X& sparse, const GF2X& parameter, const Prefixes& allowed) {
    const GF2X f = MinPolyMod(parameter, GF2XModulus(sparse));
    if (deg(f) != degree) throw std::runtime_error("incorrect parameter degree");
    const GF2XModulus field(f);
    const GF2X derivative = diff(f);
    const GF2X reciprocal = InvTrunc(reverse(f, degree), height*(2*trace_count-1)+1);
    std::vector<TraceRow> powers(polynomial_count), dual(polynomial_count);
    std::vector<GF2X> values(polynomial_count), inverses(polynomial_count);
    for (unsigned i = 1; i < polynomial_count; ++i) {
        unsigned char bytes[] = {static_cast<unsigned char>(i), static_cast<unsigned char>(i>>8)};
        values[i] = GF2XFromBytes(bytes, 2);
        inverses[i] = InvMod(values[i], f);
        GF2X numerator = values[i], inverse = inverses[i];
        const GF2X step = sqr(numerator), inverse_step = SqrMod(inverse, field);
        for (int k = 0; k < trace_count; ++k) {
            const long length = height*(2*k+1)+1;
            const GF2X reversed = reverse(MulMod(inverse, derivative, field), degree-1);
            const GF2X coordinate = MulTrunc(reversed, reciprocal, length);
            BytesFromGF2X(reinterpret_cast<unsigned char*>(powers[i][k].data()), numerator, (length+7)/8);
            BytesFromGF2X(reinterpret_cast<unsigned char*>(dual[i][k].data()), coordinate, (length+7)/8);
            if (k+1 < trace_count) {
                numerator *= step;
                MulMod(inverse, inverse, inverse_step, field);
            }
        }
    }

    long tested = 0, remaining = 0, hits = 0;
    for (int a = 2; a < polynomial_count; ++a) {
        for (int b = 1; b < a; ++b) {
            if (binary_gcd(a,b) != 1) continue;
            ++tested;
            const bool pass = allowed.accepts(powers[a], dual[b]) && allowed.accepts(powers[b], dual[a]);
            if (!pass && a >= 16) continue;
            const GF2X value = MulMod(values[a], inverses[b], field);
            const GF2X minimal = MinPolyMod(value, field);
            const bool sparse_image = weight(minimal) <= 5;
            if (sparse_image && !pass) throw std::runtime_error("false negative in direct low-height control");
            if (!pass) continue;
            ++remaining;
            if (sparse_image) {
                if (deg(minimal) != degree) throw std::runtime_error("unexpected image degree");
                ++hits;
                std::cout << "hit " << id << ' ' << a << ' ' << b;
                for (int j=1; j<degree; ++j) if (IsOne(coeff(minimal,j))) std::cout << ' ' << j;
                std::cout << '\n';
            }
        }
    }
    std::cout << "row " << id << ' ' << tested << ' ' << remaining << ' ' << hits << std::endl;
}

int main() {
    Prefixes allowed;
    std::size_t count;
    if (!(std::cin >> count)) return 1;
    for (std::size_t i=0; i<count; ++i) {
        std::uint32_t key;
        if (!(std::cin >> key)) return 1;
        allowed.add(key);
    }
    int id;
    ZZ sparse, parameter;
    while (std::cin >> id >> sparse >> parameter)
        search(id, polynomial(sparse), polynomial(parameter), allowed);
}
