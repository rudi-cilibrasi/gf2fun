// Count all prime-projection fibres of the subset products of numerical poles.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

GF2X binary_polynomial(const ZZ& mask) {
    if (mask < 0) throw std::invalid_argument("negative binary mask");
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

std::string key(const GF2X& value, long width) {
    std::string bytes(width, '\0');
    BytesFromGF2X(reinterpret_cast<unsigned char*>(bytes.data()), value, width);
    return bytes;
}

int main() {
    ZZ model;
    int count;
    std::array<ZZ, 4> primes;
    std::array<ZZ, 4> target_masks;
    if (!(std::cin >> model >> count) || count < 1 || count > 20)
        throw std::invalid_argument("invalid subset count");
    for (ZZ& p : primes) std::cin >> p;
    for (ZZ& mask : target_masks) std::cin >> mask;
    std::vector<GF2X> poles;
    std::vector<long> weights(count);
    for (int i = 0; i < count; ++i) {
        ZZ mask;
        if (!(std::cin >> mask >> weights[i])) throw std::invalid_argument("missing pole");
        poles.push_back(binary_polynomial(mask));
    }
    const GF2XModulus field(binary_polynomial(model));
    if (deg(field.f) != 1229) throw std::invalid_argument("wrong field degree");
    const ZZ group = power2_ZZ(1229)-1;
    const long width = (deg(field.f)+8)/8;
    const long size = 1L << count;
    std::vector<unsigned int> failing(size);
    for (size_t j = 0; j < primes.size(); ++j) {
        const ZZ p = primes[j];
        if (p <= 1 || group % p != 0) throw std::invalid_argument("invalid prime divisor");
        const ZZ projection = group/p;
        std::array<std::string, 4> targets;
        for (size_t t = 0; t < targets.size(); ++t)
            targets[t] = key(PowerMod(binary_polynomial(target_masks[t]), projection, field), width);
        std::vector<GF2X> values(size);
        set(values[0]);
        for (int i = 0; i < count; ++i) {
            ZZ exponent = (projection*weights[i]) % group;
            if (exponent < 0) exponent += group;
            const GF2X factor = PowerMod(poles[i], exponent, field);
            for (long k = 0; k < (1L << i); ++k)
                MulMod(values[(1L << i)+k], values[k], factor, field);
        }
        std::map<std::string, long> frequencies;
        for (long k = 0; k < size; ++k) {
            const auto label = key(values[k], width);
            ++frequencies[label];
            for (size_t t = 0; t < targets.size(); ++t)
                if (label == targets[t]) failing[k] |= 1U << t;
        }
        long largest = 0;
        for (const auto& item : frequencies) largest = std::max(largest, item.second);
        std::cout << p << " " << frequencies.size() << " " << largest;
        for (const auto& target : targets) std::cout << " " << frequencies[target];
        std::cout << "\n";
    }
    for (unsigned int bit : {1U, 2U, 4U, 8U})
        std::cout << std::count_if(failing.begin(), failing.end(), [bit](unsigned int f) { return f & bit; }) << " ";
    std::cout << "\n";
}
