// Meet in the middle on signed products of the first 50 prescribed poles.
// Each input target is projected by K. Fingerprints only select candidates;
// every match is tested by equality in the degree-1229 field.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

namespace {
GF2X binary(const ZZ& mask) {
    if (mask < 0) throw std::invalid_argument("negative binary mask");
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

uint64_t fingerprint(const GF2X& value) {
    uint64_t word = 0;
    BytesFromGF2X(reinterpret_cast<unsigned char*>(&word), value, sizeof(word));
    return word;
}

GF2X subset(uint64_t code, const std::vector<GF2X>& factors, const GF2XModulus& field, int offset = 0) {
    GF2X product;
    set(product);
    while (code) {
        const int bit = __builtin_ctzll(code);
        MulMod(product, product, factors[offset+bit], field);
        code &= code-1;
    }
    return product;
}

// One Gray-code block starts from fixed high bits and changes one low bit per step.
template<class Visit>
void walk_block(uint32_t start, uint32_t block_size, int offset, const std::vector<GF2X>& factors,
                const std::vector<GF2X>& inverses, const GF2XModulus& field,
                std::vector<GF2X> values, Visit visit) {
    const GF2X initial = subset(start, factors, field, offset);
    for (auto& v : values) MulMod(v, v, initial, field);
    uint32_t state = 0;
    for (uint32_t j = 0; j < block_size; ++j) {
        if (j) {
            const int bit = __builtin_ctz(j);
            state ^= 1U << bit;
            const GF2X& factor = (state & (1U << bit)) ? factors[offset+bit] : inverses[offset+bit];
            for (auto& v : values) MulMod(v, v, factor, field);
        }
        visit(start+state, values);
    }
}
}

int main(int argc, char** argv) {
    const int half = argc == 2 ? std::stoi(argv[1]) : 25;
    if (argc > 2 || half < 6 || half > 28) throw std::invalid_argument("half size must be between 6 and 28");
    ZZ modulus, projection;
    int n, target_count;
    if (!(std::cin >> modulus >> projection >> n >> target_count) || n < 2*half || target_count < 1)
        throw std::invalid_argument("invalid input dimensions");
    const GF2XModulus field(binary(modulus));
    if (deg(field.f) != 1229) throw std::invalid_argument("incorrect model degree");
    const ZZ group = power2_ZZ(1229)-1;
    std::vector<GF2X> factors(n), inverses(n);
    for (int i = 0; i < n; ++i) {
        ZZ mask;
        long weight;
        if (!(std::cin >> mask >> weight)) throw std::invalid_argument("missing pole");
        ZZ exponent = projection*weight % group;
        if (exponent < 0) exponent += group;
        factors[i] = PowerMod(binary(mask), exponent, field);
        inverses[i] = InvMod(factors[i], field.f);
    }
    std::vector<GF2X> goals;
    std::vector<std::string> names;
    for (int i = 0; i < target_count; ++i) {
        std::string name;
        ZZ mask;
        if (!(std::cin >> name >> mask)) throw std::invalid_argument("missing target");
        names.push_back(name);
        goals.push_back(PowerMod(binary(mask), projection, field));
    }
    const uint64_t planted = 0x291d35d80eb41ULL & ((uint64_t(1) << (2*half))-1);
    goals.push_back(subset(planted, factors, field));
    names.emplace_back("control");

    const uint32_t size = 1U << half;
    const uint32_t slot_mask = 2*size-1;
    const uint32_t block = 1U << std::min(10, half);
    std::vector<uint64_t> keys(size);
    GF2X one;
    set(one);
    #pragma omp parallel for schedule(static)
    for (uint32_t start = 0; start < size; start += block) {
        walk_block(start, block, 0, factors, inverses, field, {one},
                   [&](uint32_t state, const auto& values) { keys[state] = fingerprint(values[0]); });
    }

    // Linear probing retains both entries when different subsets share a fingerprint.
    std::vector<uint32_t> slots(2*size);
    for (uint32_t i = 0; i < size; ++i) {
        uint32_t pos = keys[i] & slot_mask;
        while (slots[pos]) pos = (pos+1) & slot_mask;
        slots[pos] = i+1;
    }
    std::vector<uint64_t> hits(goals.size());
    bool found_control = false;
    #pragma omp parallel for schedule(static)
    for (uint32_t start = 0; start < size; start += block) {
        walk_block(start, block, half, inverses, factors, field, goals,
                   [&](uint32_t right, const auto& values) {
            for (size_t j = 0; j < values.size(); ++j) {
                const uint64_t key = fingerprint(values[j]);
                uint32_t pos = key & slot_mask;
                while (slots[pos]) {
                    const uint32_t left = slots[pos]-1;
                    if (keys[left] == key && subset(left, factors, field) == values[j]) {
                        const uint64_t witness = left | (uint64_t(right) << half);
                        #pragma omp critical
                        {
                            ++hits[j];
                            if (j == goals.size()-1 && witness == planted) found_control = true;
                            std::cout << "hit " << names[j] << " " << witness << std::endl;
                        }
                    }
                    pos = (pos+1) & slot_mask;
                }
            }
        });
    }
    if (!found_control) throw std::runtime_error("missing planted subset");
    for (size_t j = 0; j < goals.size(); ++j)
        std::cout << "total " << names[j] << " " << hits[j] << " " << uint64_t(size)*size << "\n";
}
