// Real symmetric Hermitian kernels for the packed binary degree-50 frontier.
// Build with c++ -O3 -std=c++17. On x86, -mpclmul -msse4.1 accelerates products.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#if defined(__PCLMUL__) && defined(__SSE4_1__)
#include <immintrin.h>
#endif

using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr int degree = 50;
constexpr Word mask = (Word(1) << degree) - 1;

Wide carryless(Word a, Word b) {
#if defined(__PCLMUL__) && defined(__SSE4_1__)
    auto product = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    return (Wide(Word(_mm_extract_epi64(product, 1))) << 64) | Word(_mm_cvtsi128_si64(product));
#else
    Wide result = 0, term = a;
    while (b) {
        if (b & 1) result ^= term;
        term <<= 1;
        b >>= 1;
    }
    return result;
#endif
}

struct Field {
    Word modulus, reciprocal = 0;
    explicit Field(Word p) : modulus(p) {
        // Polynomial part of X^100/p. This gives the quotient of every product
        // of two reduced inputs from its high half by a second carryless product.
        Wide remainder = Wide(1) << (2*degree);
        for (int i = degree; i >= 0; --i) {
            if (remainder & (Wide(1) << (degree+i))) {
                remainder ^= Wide(p) << i;
                reciprocal |= Word(1) << i;
            }
        }
    }
    Word multiply(Word a, Word b) const {
        Wide value = carryless(a, b);
        Word quotient = Word(carryless(Word(value >> degree), reciprocal) >> degree);
        return (Word(value) ^ Word(carryless(quotient, modulus))) & mask;
    }
    Word square(Word a) const { return multiply(a,a); }
    Word frobenius(Word a, int count) const {
        while (count--) a = square(a);
        return a;
    }
    Word real_generator() const {
        for (Word s = 2; s <= mask; ++s) {
            Word trace = s, conjugate = s;
            for (int i = 1; i < 5; ++i) {
                conjugate = frobenius(conjugate,10);
                trace ^= conjugate;
            }
            if (frobenius(trace,5) != trace && frobenius(trace,2) != trace) return trace;
        }
        throw std::logic_error("could not generate the real subfield");
    }
};

struct Kernel {
    int rank = 0;
    Word relation = 0;
    std::array<Word,degree> image{}, lift{};
    void insert(Word value, Word vector) {
        while (value) {
            int i = 63 - __builtin_clzll(value);
            if (image[i] == 0) {
                image[i] = value;
                lift[i] = vector;
                ++rank;
                return;
            }
            value ^= image[i];
            vector ^= lift[i];
        }
        if (!relation) relation = vector;
    }
};

int scan(Word p, std::int64_t index, std::int64_t exponent) {
    Field field(p);
    Word u = field.real_generator();
    // Diagonal compact terms H1^2, H0*H1*T, H0^2*T^2, followed by
    // the sums of transposed off-diagonal pairs, in the binary polynomial basis.
    Word aa = field.square(10), ab = field.multiply(37,10), bb = field.square(37);
    std::array<Word,6> columns{aa, ab<<1, bb<<2, (aa<<1)^ab, (aa<<2)^bb, (ab<<2)^(bb<<1)};
    Kernel kernel;
    for (int j = 0; j < 6; ++j) {
        Word value = columns[j];
        for (int i = 0; i < 10; ++i) {
            kernel.insert(value, Word(1) << (10*j+i));
            value = field.multiply(value,u);
        }
    }
    if (kernel.rank != degree) return -1;
    std::array<Word,6> coordinates{};
    for (int j = 0; j < 6; ++j) {
        Word v = 1;
        for (int i = 0; i < 10; ++i) {
            if (kernel.relation & (Word(1) << (10*j+i))) coordinates[j] ^= v;
            v = field.multiply(v,u);
        }
    }
    auto [a,b,c,d,e,f] = coordinates;
    auto m = [&](Word x, Word y) { return field.multiply(x,y); };
    if (m(a,m(b,c)) ^ m(a,m(f,f)) ^ m(b,m(e,e)) ^ m(c,m(d,d))) return 0;
    if (m(a,b) == m(d,d) && m(a,c) == m(e,e) && m(b,c) == m(f,f)) return 0;
    std::cout << index << ' ' << p << ' ' << exponent << ' ' << u;
    for (auto value : coordinates) std::cout << ' ' << value;
    std::cout << '\n';
    return 1;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    if (!input) return 2;
    std::array<unsigned char,12> row;
    long long index = 0, total = 0, rank_two = 0, defects = 0;
    Word previous = 0;
    while (input.read(reinterpret_cast<char*>(row.data()),row.size())) {
        Word p = 0;
        for (int i = 7; i >= 0; --i) p = (p<<8) | row[i];
        std::int64_t weight = 0;
        for (int i = 11; i >= 8; --i) weight = 256*weight + row[i];
        if (weight >= (std::int64_t(1)<<31)) weight -= std::int64_t(1)<<32;
        if (p <= previous || !weight) throw std::invalid_argument("unsorted or empty incoming record");
        previous = p;
        if ((p >> degree) == 1) {
            int result = scan(p,index,weight);
            ++total;
            rank_two += result == 1;
            defects += result < 0;
        } else if (p != 2 && p != 3) throw std::invalid_argument("unexpected parent degree");
        ++index;
    }
    if (!input.eof() || input.gcount() != 0) throw std::invalid_argument("truncated input record");
    std::cout << "TOTAL " << total << ' ' << rank_two << ' ' << defects << '\n';
}
