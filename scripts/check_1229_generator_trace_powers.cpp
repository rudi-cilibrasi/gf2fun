// Generate the bilateral 64-bit odd-trace fingerprint of consecutive odd powers.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
using Word = std::uint64_t;
constexpr int n = 1229, width = 64, first_trace = 1949;
constexpr long block_size = 65536;

GF2X polynomial(const ZZ& integer) {
    if (integer <= 0) throw std::invalid_argument("invalid field mask");
    std::vector<unsigned char> bytes(NumBytes(integer));
    BytesFromZZ(bytes.data(), integer, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

// Each byte initially contains eight adjacent exponents at one trace index.
// The output bytes contain eight adjacent trace indices at one exponent.
Word transpose(Word x) {
    Word t = (x ^ (x >> 7)) & UINT64_C(0x00aa00aa00aa00aa);
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & UINT64_C(0x0000cccc0000cccc);
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & UINT64_C(0x00000000f0f0f0f0);
    return x ^ t ^ (t << 28);
}

std::vector<unsigned char> trace_plane(const GF2X& element, const GF2XModulus& field, long count) {
    const GF2X minimal = IrredPolyMod(element, field);
    if (deg(minimal) != n) throw std::runtime_error("incorrect degree for trace generator");
    const GF2X d = minimal*reverse(minimal, n);
    GF2X even, odd;
    for (long i = 0; i <= deg(d); ++i)
        if (IsOne(coeff(d, i))) SetCoeff((i & 1) ? odd : even, i/2);
    const GF2XModulus denominator(d);
    const GF2X inverse = InvTrunc(d, std::min(count, block_size));
    const GF2X shift = InvMod(PowerXMod(block_size, denominator), d);
    GF2X numerator = even*odd;
    std::vector<unsigned char> plane((count+7)/8);
    for (long start = 0; start < count; start += block_size) {
        const long length = std::min(count-start, block_size);
        const GF2X bits = MulTrunc(numerator, inverse, length);
        BytesFromGF2X(plane.data()+start/8, bits, (length+7)/8);
        if (start+length < count) MulMod(numerator, numerator, shift, denominator);
    }
    return plane;
}

Word direct_key(const GF2X& element, const GF2XModulus& field) {
    const GF2X inverse = InvMod(element, field.val());
    GF2X a = PowerMod(element, first_trace, field), b = PowerMod(inverse, first_trace, field);
    const GF2X da = SqrMod(element, field), db = SqrMod(inverse, field);
    Word key = 0;
    for (int i = 0; i < width; ++i) {
        if (IsOne(TraceMod(a+b, field))) key |= Word(1) << i;
        MulMod(a, a, da, field);
        MulMod(b, b, db, field);
    }
    return key;
}

class SortedInput {
    std::ifstream input;
    std::vector<Word> buffer = std::vector<Word>(1 << 17);
    size_t at = 0, used = 0;
public:
    explicit SortedInput(const char* name) : input(name, std::ios::binary) {
        if (!input) throw std::runtime_error("missing sorted input");
    }

    bool next(Word& word) {
        if (at == used) {
            input.read(reinterpret_cast<char*>(buffer.data()), buffer.size()*sizeof(Word));
            if (input.bad() || input.gcount() % sizeof(Word)) throw std::runtime_error("invalid key stream");
            used = input.gcount()/sizeof(Word);
            at = 0;
            if (!used) return false;
        }
        word = buffer[at++];
        return true;
    }
};

void join(const char* first, const char* second) {
    SortedInput left(first), right(second);
    Word x, y;
    bool more_x = left.next(x), more_y = right.next(y);
    while (more_x && more_y) {
        if (x < y) more_x = left.next(x);
        else if (y < x) more_y = right.next(y);
        else {
            const Word key = x;
            std::cout << key << "\n";
            while (more_x && x == key) more_x = left.next(x);
            while (more_y && y == key) more_y = right.next(y);
        }
    }
}

int main(int argc, char** argv) {
    if (argc == 4 && std::string(argv[1]) == "join") {
        const Word one = 1;
        if (*reinterpret_cast<const unsigned char*>(&one) != 1) throw std::runtime_error("join expects little endian");
        join(argv[2], argv[3]);
        return 0;
    }
    if (argc == 2 && std::string(argv[1]) == "power") {
        ZZ mask, exponent;
        while (std::cin >> mask >> exponent) {
            const GF2X model = polynomial(mask);
            if (deg(model) != n || !IterIrredTest(model) || exponent <= 0) return 2;
            const GF2XModulus field(model);
            const GF2X element = PowerXMod(exponent, field);
            const GF2X minimal = IrredPolyMod(element, field);
            if (deg(minimal) != n) return 2;
            std::array<unsigned char,(n+8)/8> bytes{};
            BytesFromGF2X(bytes.data(), minimal, bytes.size());
            std::cout << direct_key(element,field) << " " << ZZFromBytes(bytes.data(),bytes.size()) << "\n";
        }
        return 0;
    }
    if (argc != 4) return 2;
    const int shift = std::stoi(argv[1]);
    const long count = std::stol(argv[2]);
    ZZ mask, projection;
    if (!(std::cin >> mask >> projection) || projection < 1 || shift < 0 || shift >= n || count < 1 || count > 5000000)
        return 2;
    const GF2X model = polynomial(mask);
    if (deg(model) != n || !IterIrredTest(model)) return 2;
    const GF2XModulus field(model);
    const ZZ multiplier = shift ? power2_ZZ(shift)+1 : ZZ(1);
    const GF2X base = PowerXMod(projection*multiplier, field);
    std::array<std::vector<unsigned char>,width> planes;
    #pragma omp parallel for schedule(dynamic)
    for (int k = 0; k < width; ++k)
        planes[k] = trace_plane(PowerMod(base, first_trace+2*k, field), field, count);
    std::vector<Word> keys(count);
    #pragma omp parallel for schedule(static)
    for (long j = 0; j < count; j += 8) {
        for (int k = 0; k < width; k += 8) {
            Word packed = 0;
            for (int i = 0; i < 8; ++i) packed |= Word(planes[k+i][j/8]) << (8*i);
            packed = transpose(packed);
            for (long i = 0; i < std::min(8L, count-j); ++i)
                keys[j+i] |= ((packed >> (8*i)) & 255) << k;
        }
    }
    for (long i : {0L, 1L, 47L, block_size-1, block_size, count/2, count-1}) {
        if (i < count && direct_key(PowerMod(base, 2*i+1, field), field) != keys[i])
            throw std::runtime_error("trace series differs from independent field evaluation");
    }
    std::ofstream output(argv[3], std::ios::binary);
    for (Word value : keys) {
        std::array<char,8> bytes{};
        for (int i = 0; i < 8; ++i) bytes[i] = static_cast<char>(value >> (8*i));
        output.write(bytes.data(), bytes.size());
    }
    if (!output) throw std::runtime_error("cannot write fingerprints");
}
