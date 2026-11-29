// Build with C++17, OpenMP, NTL and GMP. The Python driver supplies the verified tables.
#include <NTL/GF2XFactoring.h>
#include "partner_shift_traces_1229.hpp"
#include "projected_trace_cache_1229.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using namespace NTL;
using projected_trace_cache_1229::binary;
using projected_trace_cache_1229::signature;
using projected_trace_cache_1229::Word;
constexpr int degree = 1229;

void profiles(const GF2XModulus& field) {
    const std::array<std::tuple<int,int,int>,5> cases{{
        {2,1,5}, {27,1,609}, {11,6,610}, {13,1,609}, {351,1,609}}};
    for (auto [numerator, denominator, expected] : cases) {
        const auto value = MulMod(binary(to_ZZ(numerator)),
                                  InvMod(binary(to_ZZ(denominator)),field.val()),field);
        const auto f = IrredPolyMod(value,field);
        if (deg(f) != degree) throw std::runtime_error("incorrect coordinate degree");
        const GF2XModulus mod(f);
        GF2X x(1,1), t(x);
        int least = 615;
        std::vector<int> shifts;
        for (int j = 0; j < degree; ++j) {
            GF2X a(f), b(t), c, d(0,1), quotient, remainder;
            while (deg(b) > 614) {
                DivRem(quotient,remainder,a,b);
                swap(a,b); swap(b,remainder);
                remainder = c+quotient*d;
                swap(c,d); swap(d,remainder);
            }
            if (deg(d) <= 614) {
                if (!IsOne(GCD(b,d)) || MulMod(t,d,mod) != b)
                    throw std::runtime_error("invalid rational reconstruction");
                if (j && (!IsZero(diff(b)) || !IsZero(diff(d)))) {
                    int height = std::max(deg(b),deg(d));
                    if (height < least) { least = height; shifts.clear(); }
                    if (height == least) shifts.push_back(j);
                }
            }
            SqrMod(t,t,mod);
        }
        if (t != x || least != expected) throw std::runtime_error("incorrect Frobenius profile");
        std::cout << numerator << '/' << denominator << " minimum " << least << " at";
        for (int j : shifts) std::cout << ' ' << j;
        std::cout << '\n';
    }
}

struct Model {
    GF2XModulus field;
    ZZ k, c;
    std::array<ZZ,4> primes;
    GF2X control;
    std::vector<int> masks, cubic_masks;
    std::vector<ZZ> cubic_logs;
    void read() {
        ZZ dense, seed;
        int count, count_cubic;
        std::cin >> dense >> k >> c >> seed;
        for (auto& p : primes) std::cin >> p;
        std::cin >> count >> count_cubic;
        if (count != 52488 || count_cubic != 17497) throw std::runtime_error("incorrect table size");
        build(field,binary(dense)); control = binary(seed);
        masks.resize(count); cubic_masks.resize(count_cubic); cubic_logs.resize(count_cubic);
        for (auto& m : masks) std::cin >> m;
        for (int i = 0; i < count_cubic; ++i) std::cin >> cubic_masks[i] >> cubic_logs[i];
        if (!std::cin) throw std::runtime_error("incomplete coordinate input");
    }
};

Word low_word(const GF2X& x) {
    std::array<unsigned char,8> buf;
    BytesFromGF2X(buf.data(),x,8);
    Word w = 0;
    for (int i = 0; i < 8; ++i) w |= Word(buf[i]) << (8*i);
    return w;
}

void orders(const Model& model) {
    const auto& f = model.field;
    const auto octic_fifth = PowerMod(binary(to_ZZ(351)),5,f);
    const auto projected_x = PowerXMod(model.k,f);
    const auto w = MulMod(binary(to_ZZ(11)),InvMod(binary(to_ZZ(6)),f.val()),f);
    using Orbit = std::map<Word,std::pair<GF2X,int>>;
    std::array<Orbit,4> orbits;
    for (int p = 0; p < 4; ++p) {
        auto start = PowerMod(octic_fifth,model.k*model.c/model.primes[p],f), point = start;
        if (IsOne(start)) throw std::runtime_error("octic fails a known-prime test");
        for (int t = 0; t < degree; ++t) {
            if (!orbits[p].emplace(low_word(point),std::make_pair(point,(degree-t)%degree)).second)
                throw std::runtime_error("ambiguous known-prime orbit key");
            SqrMod(point,point,f);
        }
        if (point != start) throw std::runtime_error("incorrect known-prime Frobenius orbit");
    }
    int failed = 0, at_zero = 0;
    std::array<int,4> prime_counts{};
    #pragma omp parallel for schedule(dynamic,64) reduction(+:failed,at_zero)
    for (int mask : model.masks) {
        auto raw = binary(to_ZZ(mask));
        auto known_part = PowerMod(raw,model.c*(40/deg(raw)),f);
        std::array<int,4> shifts;
        shifts.fill(-1);
        for (int p = 0; p < 4; ++p) {
            auto point = PowerMod(known_part,model.k/model.primes[p],f);
            const auto it = orbits[p].find(low_word(point));
            if (it != orbits[p].end() && point == it->second.first) {
                shifts[p] = it->second.second;
                #pragma omp atomic
                ++prime_counts[p];
            }
        }
        std::sort(shifts.begin(),shifts.end());
        if (std::binary_search(shifts.begin(),shifts.end(),0)) ++at_zero;
        for (int i = 0; i < 4; ++i)
            if (shifts[i] >= 0 && (!i || shifts[i-1] != shifts[i])) ++failed;
    }
    int cubic_failures = 0, bad_logs = 0, bad_indices = 0;
    #pragma omp parallel for schedule(dynamic,32) reduction(+:cubic_failures,bad_logs,bad_indices)
    for (int i = 0; i < int(model.cubic_masks.size()); ++i) {
        auto v = CompMod(binary(to_ZZ(model.cubic_masks[i])),w,f);
        if (PowerMod(v,model.k,f) != PowerMod(projected_x,model.cubic_logs[i],f)) ++bad_logs;
        const auto known_part = PowerMod(v,model.c,f);
        unsigned failures = 0;
        for (int j = 0; j < 4; ++j)
            if (IsOne(PowerMod(known_part,model.k/model.primes[j],f))) failures |= 1u << j;
        if (failures != (model.cubic_masks[i] == 0x197b7d ? 2u : 0u)) ++bad_indices;
        if (failures) {
            ++cubic_failures;
            #pragma omp critical
            std::cout << "cubic exception " << model.cubic_masks[i] << '\n';
        }
    }
    if (bad_logs || bad_indices || cubic_failures != 1)
        throw std::runtime_error("incorrect cubic logarithm or order");
    if (failed != 3155 || at_zero != 3 || prime_counts != std::array<int,4>{1794,1361,0,0})
        throw std::runtime_error("incorrect known-prime octic census");
    std::cout << "cubic failures " << cubic_failures << "; octic failures " << failed
              << "; untwisted " << at_zero << "; by prime";
    for (auto count : prime_counts) std::cout << ' ' << count;
    std::cout << std::endl;
}

void sparse(const Model& model, const std::string& path, bool cubic) {
    std::vector<Word> full(319583*8);
    std::ifstream file(path,std::ios::binary);
    for (auto& w : full) {
        std::array<unsigned char,8> b{};
        if (!file.read(reinterpret_cast<char*>(b.data()),8)) throw std::runtime_error("short trace cache");
        for (int j = 0; j < 8; ++j) w |= Word(b[j]) << (8*j);
    }
    if (file.peek() != EOF) throw std::runtime_error("extra trace cache bytes");
    std::sort(full.begin(),full.end());
    std::vector<Word> prefix(Word(1)<<26);
    for (auto v : full) {
        auto key = std::uint32_t(v);
        prefix[key>>6] |= Word(1)<<(key&63);
    }
    const auto& f = model.field;
    const partner_shift_traces::NormalBasis basis(f);
    const auto tr = TraceVec(f.val());
    const auto target = PowerMod(binary(to_ZZ(cubic ? 13 : 351)),model.k*(cubic ? 20 : 5),f);
    const auto right = basis.powers(target,f,false);
    const auto seed = PowerMod(model.control,model.k,f);
    const auto seed_key = signature(ProjectPowers(tr,128,seed,f),1);
    if (!std::binary_search(full.begin(),full.end(),seed_key)) throw std::runtime_error("missing sparse control");
    for (int shift : {0,17,613,819}) {
        auto planted = MulMod(seed,InvMod(target,f.val()),f);
        for (int j = 0; j < (degree-shift)%degree; ++j) SqrMod(planted,planted,f);
        auto keys = basis.correlate(basis.powers(planted,f,true),right);
        for (int j = 0; j < shift; ++j) SqrMod(planted,planted,f);
        if (keys[shift] != std::uint32_t(seed_key) || MulMod(planted,target,f) != seed)
            throw std::runtime_error("incorrect planted shift");
    }
    long partial = 0, complete = 0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:partial,complete)
    for (int mask : model.masks) {
        auto a = binary(to_ZZ(mask));
        int exponent = (cubic ? 60 : 40)/deg(a);
        auto z = InvMod(PowerMod(a,model.k*exponent,f),f.val());
        auto keys = basis.correlate(basis.powers(z,f,true),right);
        int previous = 0;
        for (int j = 0; j < degree; ++j) {
            auto key = keys[j];
            if (!(prefix[key>>6] & (Word(1)<<(key&63)))) continue;
            ++partial;
            for (; previous < j; ++previous) SqrMod(z,z,f);
            auto v = MulMod(z,target,f);
            auto bits = signature(ProjectPowers(tr,128,v,f),1);
            if (std::uint32_t(bits) != key) throw std::runtime_error("incorrect trace prefix");
            if (std::binary_search(full.begin(),full.end(),bits)) {
                ++complete;
                #pragma omp critical
                std::cout << "64-bit orbit candidate " << mask << ' ' << j << std::endl;
            }
        }
    }
    if (complete || partial != (cubic ? 38139 : 38434))
        throw std::runtime_error("unexpected projected sparse census");
    std::cout << "sparse census " << model.masks.size()*degree << " prefixes " << partial
              << " full signatures " << complete << std::endl;
}

int main(int argc,char** argv) {
    if (argc < 2) return 1;
    Model model;
    model.read();
    const std::string mode(argv[1]);
    if (mode == "profiles" && argc == 2) profiles(model.field);
    else if (mode == "orders" && argc == 2) orders(model);
    else if ((mode == "sparse" || mode == "sparse-cubic") && argc == 3)
        sparse(model,argv[2],mode == "sparse-cubic");
    else return 1;
}
