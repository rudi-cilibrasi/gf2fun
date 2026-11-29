// Read the decompressed G2P1 archive on stdin and check each prime-order projection.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
constexpr unsigned width = 23;
constexpr unsigned count = 52488;

unsigned read_uint32() {
    std::array<unsigned char, 4> bytes;
    if (!std::cin.read(reinterpret_cast<char*>(bytes.data()), bytes.size()))
        throw std::runtime_error("truncated integer");
    unsigned result = 0;
    for (unsigned j = 0; j < bytes.size(); ++j) result |= unsigned(bytes[j]) << (8*j);
    return result;
}

struct Row {
    unsigned mask;
    std::array<unsigned char, width> exponent;
};

GF2X polynomial(unsigned mask) {
    GF2X f;
    for (int j = 0; mask; mask >>= 1, ++j)
        if (mask & 1) SetCoeff(f, j);
    return f;
}

GF2X field_polynomial(const ZZ& modulus_mask) {
    std::array<unsigned char, 154> bytes{};
    if (NumBits(modulus_mask) != 1230) throw std::runtime_error("incorrect binary field degree");
    BytesFromZZ(bytes.data(), modulus_mask, bytes.size());
    const GF2X f = GF2XFromBytes(bytes.data(), bytes.size());
    GF2X model;
    for (int e : {5120, 3073, 2048, 1025, 0}) SetCoeff(model, e);
    if (!IsZero(model % f) || !IterIrredTest(f)) throw std::runtime_error("incorrect Frobenius model");
    return f;
}

void verify_scalar(const GF2X& f, const ZZ& exponent) {
    const ZZ group = power2_ZZ(1229)-1;
    if (exponent < 0 || exponent >= group || !IsOne(GCD(exponent, group)))
        throw std::runtime_error("incorrect Seroussi multiplier exponent or order");
    const GF2XModulus field(f);
    const GF2X multiplier = PowerXMod(exponent, field);
    if (!IsOne(MulMod(multiplier, polynomial(9), field)))
        throw std::runtime_error("incorrect full-field power for (1+g^3)^(-1)");
    const GF2X h = MinPolyMod(multiplier, field);
    if (deg(h) != 1229 || weight(h) != 607 || !IsZero(CompMod(h, multiplier, field)))
        throw std::runtime_error("incorrect minimal polynomial for the Seroussi multiplier");
    std::cout << "Verified primitive Seroussi multiplier (1+g^3)^(-1), minimal polynomial weight 607.\n";
}

void verify(const GF2X& f, int jobs) {
    const GF2XModulus field(f);
    const ZZ p = to_ZZ("9536289355314392579996071515160583098298616686033085857");
    const ZZ group = power2_ZZ(1229)-1;
    if (!IsZero(group % p)) throw std::runtime_error("incorrect projection divisor");
    const ZZ projection = group/p;
    GF2X base = PowerXMod(projection, field);
    if (IsOne(base) || !IsOne(PowerMod(base, p, field))) throw std::runtime_error("bad generator projection");

    char magic[4];
    if (!std::cin.read(magic, 4) || std::memcmp(magic, "G2P1", 4) || read_uint32() != count)
        throw std::runtime_error("incorrect archive header");
    std::vector<Row> rows(count);
    unsigned previous = 1;
    for (auto& row : rows) {
        row.mask = read_uint32();
        if (!std::cin.read(reinterpret_cast<char*>(row.exponent.data()), width))
            throw std::runtime_error("truncated residue");
        if (row.mask <= previous || row.mask >= (2u << 20) || ZZFromBytes(row.exponent.data(), width) >= p)
            throw std::runtime_error("invalid mask or exponent");
        previous = row.mask;
    }
    if (rows[0].mask != 2 || !IsOne(ZZFromBytes(rows[0].exponent.data(), width)))
        throw std::runtime_error("incorrect generator normalization");
    if (std::cin.peek() != std::char_traits<char>::eof() || std::cin.bad())
        throw std::runtime_error("trailing data or stream error");

    std::vector<std::array<GF2X, 256>> powers(width);
    for (auto& window : powers) {
        set(window[0]);
        for (unsigned j = 1; j < window.size(); ++j) MulMod(window[j], window[j-1], base, field);
        for (int k = 0; k < 8; ++k) SqrMod(base, base, field);
    }
    std::atomic<unsigned> bad(0);
    #pragma omp parallel num_threads(jobs)
    {
        const GF2XModulus local(f);
        #pragma omp for schedule(static)
        for (unsigned i = 0; i < count; ++i) {
            const auto& row = rows[i];
            GF2X factor = polynomial(row.mask);
            if (20 % deg(factor) || !IterIrredTest(factor)) {
                bad.store(row.mask);
                continue;
            }
            GF2X left(1);
            for (unsigned j = 0; j < width; ++j) {
                if (row.exponent[j]) MulMod(left, left, powers[j][row.exponent[j]], local);
            }
            if (left != PowerMod(factor, projection, local)) bad.store(row.mask);
        }
    }
    if (bad.load()) throw std::runtime_error("identity or irreducibility failed at mask " + std::to_string(bad.load()));
    // The number of irreducibles dividing T^(2^20)-T is 2+1+3+6+99+52377.
    std::cout << "All 52488 prime-order field powers and irreducible factor masks verified.\n";
}
}

int main(int argc, char** argv) {
    try {
        if (argc == 4 && std::string(argv[2]) == "--scalar") {
            verify_scalar(field_polynomial(NTL::to_ZZ(argv[1])), NTL::to_ZZ(argv[3]));
            return 0;
        }
        if (argc != 3) throw std::runtime_error("expected field modulus (decimal) and thread count");
        int jobs = std::stoi(argv[2]);
        if (jobs < 1) throw std::runtime_error("invalid thread count");
        verify(field_polynomial(NTL::to_ZZ(argv[1])), jobs);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
