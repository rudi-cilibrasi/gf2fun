// Build with C++17, -O3 -fopenmp -lntl -lgmp. The Python driver checks inputs.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
using Word = std::uint64_t;
constexpr int degree = 1229;
constexpr int conductor = 2 * degree + 1;
constexpr int first_moment = 1949;
constexpr int width = 64;
constexpr int columns = 2 * (degree / 2 - 1);
using Coordinates = std::array<Word, (degree + 63) / 64>;
using RootPair = std::array<Coordinates, 2>;
using ImageRow = std::array<Word, columns>;
using Packed = std::array<unsigned char, (degree + 8) / 8>;
static_assert(sizeof(unsigned long) == sizeof(Word));
std::array<int, degree> places;

GF2X cyclic_modulus(int length) {
    GF2X modulus(0, 1);
    SetCoeff(modulus, length);
    return modulus;
}

Word bit_at(const GF2X& poly, int index) {
    if (index / 64 >= poly.xrep.length()) return 0;
    return (poly.xrep[index / 64] >> (index % 64)) & 1UL;
}

GF2X expand_coordinates(const Coordinates& bits) {
    GF2X result;
    for (int i = 0; i < degree; ++i) {
        if ((bits[i / 64] >> (i % 64)) & 1UL) {
            SetCoeff(result, places[i]);
            SetCoeff(result, conductor - places[i]);
        }
    }
    return result;
}

GF2X normal_coordinates(const GF2X& symmetric) {
    Coordinates bits{};
    for (int i = 0; i < degree; ++i)
        bits[i / 64] |= bit_at(symmetric, places[i]) << (i % 64);
    return GF2XFromBytes(reinterpret_cast<const unsigned char*>(bits.data()), sizeof(bits));
}

// Substitute T^-1 modulo T^degree+1, folding index degree back to zero.
GF2X reverse_cyclic(const GF2X& poly) {
    auto result = reverse(poly, degree);
    if (IsOne(coeff(result, degree))) {
        SetCoeff(result, degree, 0);
        result += 1;
    }
    return result;
}

void compute_images(const RootPair& pair, const ZZ& projection,
                    ImageRow& images, Word& identity) {
    const GF2XModulus field(cyclic_modulus(conductor)), cyclic(cyclic_modulus(degree));
    auto root = expand_coordinates(pair[0]), inverse = expand_coordinates(pair[1]);
    if (!IsOne(projection)) {
        root = PowerMod(root, projection, field);
        inverse = PowerMod(inverse, projection, field);
    }
    auto a = PowerMod(root, first_moment, field);
    auto b = PowerMod(inverse, first_moment, field);
    const auto root_squared = SqrMod(root, field), inverse_squared = SqrMod(inverse, field);
    images.fill(0);
    identity = 0;
    for (int k = 0; k < width; ++k) {
        const auto u = normal_coordinates(a), v = normal_coordinates(b);
        Word parity = 0;
        for (long i = 0; i < u.xrep.length(); ++i) parity ^= u.xrep[i];
        for (long i = 0; i < v.xrep.length(); ++i) parity ^= v.xrep[i];
        identity |= Word(__builtin_parityll(parity)) << k;

        const auto u_reverse = reverse_cyclic(u), v_reverse = reverse_cyclic(v);
        const auto same = MulMod(u, u_reverse, cyclic) + MulMod(v, v_reverse, cyclic);
        const auto cross = MulMod(u, v_reverse, cyclic);
        for (int j = 2; j <= degree / 2; ++j) {
            const int col = 2 * (j - 2);
            images[col] |= bit_at(same, j) << k;
            images[col + 1] |= (bit_at(cross, j) ^ bit_at(cross, degree - j)) << k;
        }
        MulMod(a, a, root_squared, field);
        MulMod(b, b, inverse_squared, field);
    }
}

Word polynomial_key(const GF2X& minimal) {
    if (deg(minimal) != degree) throw std::invalid_argument("unexpected orbit degree");
    constexpr long precision = first_moment + 2 * width;
    GF2X series;
    for (const GF2X& d : {minimal, reverse(minimal, degree)})
        series += MulTrunc(diff(d), InvTrunc(d, precision), precision);
    Word key = 0;
    for (int k = 0; k < width; ++k)
        key |= bit_at(series, first_moment + 2 * k - 1) << k;
    return key;
}

GF2X unpack(const ZZ& integer) {
    std::vector<unsigned char> bytes(NumBytes(integer));
    BytesFromZZ(bytes.data(), integer, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

void scan(const char* input_path, const std::string& output_path, long count, const ZZ& projection) {
    std::ifstream input(input_path, std::ios::binary);
    std::ofstream output(output_path, std::ios::binary), direct(output_path + ".identity", std::ios::binary);
    for (long i = 0; i < count; i += 128) {
        int size = std::min(128L, count - i);
        std::vector<RootPair> pairs(size);
        std::vector<ImageRow> images(size);
        std::vector<Word> identity(size);
        if (!input.read(reinterpret_cast<char*>(pairs.data()), sizeof(RootPair) * size))
            throw std::runtime_error("short coordinate file");
        #pragma omp parallel for schedule(static)
        for (int j = 0; j < size; ++j)
            compute_images(pairs[j], projection, images[j], identity[j]);
        output.write(reinterpret_cast<const char*>(images.data()), sizeof(ImageRow) * size);
        direct.write(reinterpret_cast<const char*>(identity.data()), sizeof(Word) * size);
        if (!output || !direct) throw std::runtime_error("cannot write image fingerprints");
    }
    if (input.peek() != EOF) throw std::runtime_error("trailing coordinates");
}

void references(const char* input_path, const char* output_path, long count,
                const ZZ& projection, const ZZ& modulus) {
    std::ifstream input(input_path, std::ios::binary);
    std::ofstream output(output_path, std::ios::binary);
    const GF2XModulus field(unpack(modulus));
    for (long i = 0; i < count; i += 512) {
        int size = std::min(512L, count - i);
        std::vector<Packed> masks(size);
        std::vector<Word> keys(size);
        if (!input.read(reinterpret_cast<char*>(masks.data()), sizeof(Packed) * size))
            throw std::runtime_error("short reference file");
        #pragma omp parallel for schedule(static)
        for (int j = 0; j < size; ++j) {
            auto element = GF2XFromBytes(masks[j].data(), masks[j].size());
            if (!IsOne(projection)) element = PowerMod(element, projection, field);
            keys[j] = polynomial_key(IrredPolyMod(element, field));
        }
        output.write(reinterpret_cast<const char*>(keys.data()), sizeof(Word) * size);
        if (!output) throw std::runtime_error("cannot write reference fingerprints");
    }
    if (input.peek() != EOF) throw std::runtime_error("trailing references");
}

// Recompute suspected equalities directly in polynomial bases.
void exact() {
    ZZ modulus, value, exponent;
    while (std::cin >> modulus >> value >> exponent) {
        const GF2XModulus field(unpack(modulus));
        const auto root = PowerMod(unpack(value), exponent, field);
        const auto minimal = IrredPolyMod(root, field);
        Packed packed;
        BytesFromGF2X(packed.data(), minimal, packed.size());
        std::cout << polynomial_key(minimal) << ' ' << ZZFromBytes(packed.data(), packed.size()) << '\n';
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "exact") {
        exact();
        return 0;
    }
    if (argc < 6) return 2;
    const long count = std::stol(argv[4]);
    const auto projection = NTL::conv<NTL::ZZ>(argv[5]);
    if (count <= 0 || projection < 1) return 2;
    if (argc == 6 && std::string(argv[1]) == "scan") {
        places[0] = 1;
        for (int i = 1; i < degree; ++i) places[i] = 2 * places[i - 1] % conductor;
        scan(argv[2], argv[3], count, projection);
    } else if (argc == 7 && std::string(argv[1]) == "references") {
        references(argv[2], argv[3], count, projection, NTL::conv<NTL::ZZ>(argv[6]));
    } else return 2;
}
