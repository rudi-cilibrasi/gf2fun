// Compile with c++ -O3 check_1229_height_two_radon.cpp -lntl -lgmp -o radon
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <NTL/lzz_pX.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
constexpr long prime = 36871;
constexpr long dimension = 524800;

void require(bool test, const char* description) {
    if (!test) throw std::runtime_error(description);
}

GF2X binary_polynomial(const ZZ& value) {
    require(value >= 0, "negative mask");
    std::vector<unsigned char> bytes(std::max(1L, NumBytes(value)));
    BytesFromZZ(bytes.data(), value, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

void check_field() {
    ZZ modulus, constant_generator, certified_generator;
    require(bool(std::cin >> modulus >> constant_generator >> certified_generator), "missing model");
    GF2XModulus F(binary_polynomial(modulus));
    const GF2X w = binary_polynomial(constant_generator);
    const GF2X g = binary_polynomial(certified_generator);
    const GF2X x(1, 1);
    require(deg(F) == 12290, "wrong absolute field degree");
    GF2X place, power(1);
    for (int i = 0; i < 5; ++i) {
        int bits;
        require(bool(std::cin >> bits) && bits >= 0 && bits < 1024, "bad quartic coefficient");
        GF2X c;
        for (int j = 9; j >= 0; --j) {
            c = MulMod(c, w, F);
            if ((bits >> j) & 1) c += 1;
        }
        place += MulMod(c, power, F);
        power = MulMod(power, x, F);
    }
    long anchor, target;
    require(bool(std::cin >> anchor >> target), "missing exponents");
    require(0 < anchor && anchor < prime && 0 < target && target < prime, "invalid prime projections");
    const ZZ G = power2_ZZ(1229)-1, extended = power2_ZZ(12290)-1;
    require(G % prime == 0 && extended % prime == 0, "wrong prime projection");
    const GF2X base = PowerMod(g, G/prime, F);
    require(!IsOne(base) && IsOne(PowerMod(base, prime, F)), "base does not have order 36,871");
    // W_0 is the square of N_{F_(2^12290)/F_(2^1229)}(x).
    require(PowerMod(x, 2*(extended/prime), F) == PowerMod(base, anchor, F), "incorrect W_0 projection");
    require(PowerMod(place, extended/prime, F) == PowerMod(base, target, F), "incorrect quartic projection");
    std::cout << "Verified original-field logs " << anchor << " and " << target << ".\n";
}

uint32_t read_word() {
    unsigned char bytes[4];
    require(bool(std::cin.read(reinterpret_cast<char*>(bytes), 4)), "short moment stream");
    return uint32_t(bytes[0]) | (uint32_t(bytes[1]) << 8) | (uint32_t(bytes[2]) << 16) |
           (uint32_t(bytes[3]) << 24);
}

void check_rank() {
    zz_p::init(prime);
    vec_zz_p seq;
    seq.SetLength(2*dimension);
    zz_pX series;
    for (long i = 0; i < seq.length(); ++i) {
        const auto value = read_word();
        require(value < prime, "noncanonical moment");
        seq[i] = long(value);
        SetCoeff(series, i, seq[i]);
    }
    require(std::cin.peek() == std::char_traits<char>::eof(), "trailing moment data");
    zz_pX c;
    MinPolySeq(c, seq, dimension);
    require(deg(c) == dimension && IsOne(LeadCoeff(c)) && rep(coeff(c,0)) == 16553,
            "the projected sequence does not certify invertibility");
    require(deg(MulTrunc(series, reverse(c), 2*dimension)) < dimension, "recurrence fails");
    for (long i = 0; i <= dimension; ++i) {
        const uint32_t value = rep(coeff(c,i));
        for (int j = 0; j < 4; ++j) std::cout.put(char((value >> (8*j)) & 255));
    }
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected field or rank");
        const std::string mode(argv[1]);
        if (mode == "field") check_field();
        else if (mode == "rank") check_rank();
        else throw std::runtime_error("expected field or rank");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
