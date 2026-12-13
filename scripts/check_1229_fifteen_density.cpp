// Build with C++17, -O3 -march=native -lntl -lgmp.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include <unordered_set>

using namespace NTL;

static GF2X binary_polynomial(const ZZ& bits) {
    if (bits<=0 || NumBits(bits)>1230) throw std::invalid_argument("bad field mask");
    unsigned char bytes[154];
    BytesFromZZ(bytes,bits,154);
    return GF2XFromBytes(bytes,154);
}

static std::string key(const GF2X& z) {
    std::string data(154,0);
    BytesFromGF2X(reinterpret_cast<unsigned char*>(data.data()),z,154);
    return data;
}

using Labels = std::unordered_set<std::string>;

static Labels products(const std::vector<GF2X>& steps, int start, const GF2XModulus& field) {
    std::vector<GF2X> values(1, GF2X(1));
    values.reserve(531441);
    for (int j=start; j<24; j+=2) {
        const auto n = values.size();
        const auto inverse = InvMod(steps[j], field);
        for (size_t i=0; i<n; ++i) {
            values.push_back(MulMod(values[i], steps[j], field));
            values.push_back(MulMod(values[i], inverse, field));
        }
    }
    Labels labels;
    for (size_t i=1; i<values.size(); ++i) {
        if (IsOne(values[i])) throw std::runtime_error("zero half difference");
        labels.insert(key(values[i]));
    }
    return labels;
}

int main() {
    ZZ modulus, anchor;
    if (!(std::cin >> modulus >> anchor)) throw std::invalid_argument("missing field");
    const GF2XModulus field(binary_polynomial(modulus));
    if (deg(field.f)!=1229) throw std::invalid_argument("wrong field degree");
    const ZZ order = power2_ZZ(1229)-1;
    std::array<ZZ,4> primes;
    for (auto& p : primes)
        if (!(std::cin >> p) || p<=1 || order%p!=0) throw std::invalid_argument("bad prime");
    std::vector<GF2X> terms;
    for (int i=0; i<128; ++i) {
        ZZ v;
        if (!(std::cin >> v) || v<=0) throw std::invalid_argument("bad term");
        terms.push_back(binary_polynomial(v));
    }
    for (int j=0; j<4; ++j) {
        const ZZ power = order/primes[j];
        std::vector<GF2X> steps;
        for (int i=0; i<(j<2 ? 128 : 24); ++i)
            steps.push_back(PowerMod(terms[i],power,field));
        if (j<2) {
            const auto step = PowerMod(binary_polynomial(anchor),power,field);
            GF2X z(1);
            std::map<std::string,long> index;
            for (long i=0; i<primes[j]; ++i) {
                index.emplace(key(z),i);
                z = MulMod(z,step,field);
            }
            if (long(index.size())!=primes[j]) throw std::runtime_error("bad generator");
            for (const auto& value : steps) std::cout << index.at(key(value)) << ' ';
            std::cout << '\n';
        } else {
            const auto left = products(steps,0,field);
            for (const auto& label : products(steps,1,field))
                if (left.count(label)) throw std::runtime_error("zero subset difference");
        }
    }
    std::cout << "separated\n";
}
