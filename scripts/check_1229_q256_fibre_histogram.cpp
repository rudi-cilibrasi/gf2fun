// Compile with c++ -O3 -std=c++17. The degree-32 census uses four GiB.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint32_t;

class BinaryField {
public:
    BinaryField(unsigned n, std::uint64_t polynomial)
        : degree(n), size(std::uint64_t{1} << n), mask(size - 1),
          low(polynomial - size), inverse_generator(polynomial >> 1) {
        if (n < 1 || n > 32 || polynomial < size || polynomial >= 2*size || !(polynomial & 1))
            throw std::runtime_error("invalid binary field presentation");
    }

    Word forward(Word x) const { return ((x << 1) & mask) ^ (low * (x >> (degree-1))); }
    Word backward(Word x) const { return (x >> 1) ^ (inverse_generator * (x & 1)); }

    Word multiply(Word a, Word b) const {
        Word product = 0;
        while (b) {
            if (b & 1) product ^= a;
            a = forward(a);
            b >>= 1;
        }
        return product;
    }

    Word trace_mask() const {
        Word result = 0;
        for (unsigned i = 0; i < degree; ++i) {
            Word x = Word{1} << i;
            Word trace = 0;
            for (unsigned j = 0; j < degree; ++j) {
                trace ^= x;
                x = multiply(x, x);
            }
            if (trace > 1 || x != (Word{1} << i)) throw std::runtime_error("invalid trace");
            if (trace) result |= Word{1} << i;
        }
        return result;
    }

    const unsigned degree;
    const std::uint64_t size;

private:
    const Word mask, low, inverse_generator;
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: fibre_histogram degree primitive-polynomial-mask\n";
        return 1;
    }
    unsigned n = std::stoul(argv[1]);
    if (!n || n > 32) return 1;
    BinaryField field(n, std::stoull(argv[2], nullptr, 0));
    const std::uint64_t order = field.size-1;
    std::vector<std::uint8_t> multiplicity(field.size);
    Word fourth = 1, third = 1, inverse = 1, inverse_squared = 1;
    constexpr unsigned batch = 192;
    std::array<Word, batch> image;
    for (std::uint64_t start = 0; start < order; start += batch) {
        unsigned count = std::min<std::uint64_t>(batch, order-start);
        for (unsigned i = 0; i < count; ++i) {
            image[i] = fourth ^ third ^ 1 ^ inverse ^ inverse_squared;
            __builtin_prefetch(&multiplicity[image[i]], 1, 0);
            fourth = field.forward(field.forward(field.forward(field.forward(fourth))));
            third = field.forward(field.forward(field.forward(third)));
            inverse = field.backward(inverse);
            inverse_squared = field.backward(field.backward(inverse_squared));
            if (inverse == 1 && start+i+1 != order) throw std::runtime_error("short field cycle");
        }
        for (unsigned i = 0; i < count; ++i) ++multiplicity[image[i]];
    }
    if (fourth != 1 || third != 1 || inverse != 1 || inverse_squared != 1)
        throw std::runtime_error("incomplete field cycle");

    // At y=1+u the parity character is the trace of y+1/u^3.
    // The nonzero u run through every unramified finite value exactly once.
    const Word trace = field.trace_mask();
    std::array<std::array<std::uint64_t, 7>, 2> counts{};
    std::array<unsigned, batch> parity;
    Word u = 1, inverse_cube = 1;
    for (std::uint64_t start = 0; start < order; start += batch) {
        unsigned count = std::min<std::uint64_t>(batch, order-start);
        for (unsigned i = 0; i < count; ++i) {
            image[i] = 1 ^ u;
            parity[i] = __builtin_parity((image[i] ^ inverse_cube) & trace);
            __builtin_prefetch(&multiplicity[image[i]], 0, 0);
            u = field.forward(u);
            inverse_cube = field.backward(field.backward(field.backward(inverse_cube)));
        }
        for (unsigned i = 0; i < count; ++i) {
            unsigned roots = multiplicity[image[i]];
            if (roots > 6) throw std::runtime_error("oversize fibre");
            ++counts[parity[i]][roots];
        }
    }
    for (const auto& row : counts) {
        for (unsigned i = 0; i < row.size(); ++i) std::cout << (i ? " " : "") << row[i];
        std::cout << '\n';
    }
}
