// Low-64-bit quotient labels and their complete collision groups.
// Build with c++ -std=c++17 -O3 -fopenmp scripts/quotient_classes_1229.cpp -lgmp -o quotient_classes
#include <gmp.h>
#include <omp.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Limb = mp_limb_t;
constexpr int limbs = 15;
constexpr unsigned bins = 256;
using Value = std::array<Limb, limbs>;
constexpr unsigned numerator_count = 1227;
constexpr unsigned exponent_count = 1000827;
constexpr unsigned total = numerator_count * exponent_count;

struct __attribute__((packed)) Record {
    uint64_t key;
    uint32_t row;
};
static_assert(sizeof(Record) == 12 && GMP_NUMB_BITS == 64);

template <typename T> void read(std::ifstream& input, T* target, size_t count) {
    input.read(reinterpret_cast<char*>(target), sizeof(T)*count);
    if (!input) throw std::runtime_error("truncated quotient input");
}

// a is preconditioned by R=2^(64*limbs). Each step cancels one low
// limb of a*b by adding a multiple of the odd modulus.
uint64_t quotient_key(const Value& a, const Value& b, const Value& modulus, Limb inverse) {
    std::array<Limb, 2*limbs> product;
    mpn_mul_n(product.data(),a.data(),b.data(),limbs);
    Limb carry = 0;
    for (int j = 0; j < limbs; ++j) {
        Limb upper = mpn_addmul_1(product.data()+j,modulus.data(),limbs,product[j]*inverse);
        Limb previous = product[limbs+j];
        Limb next = previous+upper+carry;
        product[limbs+j] = next;
        carry = (next < previous || (carry && next == previous));
    }
    const Limb* reduced = product.data()+limbs;
    bool subtract = carry || mpn_cmp(reduced,modulus.data(),limbs) >= 0;
    return reduced[0] - (subtract ? modulus[0] : 0);
}

using Buckets = std::array<std::vector<Record>, bins>;
}

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) {
        std::cerr << "usage: quotient_classes INPUT GROUPS THREADS PASSES [--both]\n";
        return 1;
    }
    bool both = argc == 6;
    if (both && std::string(argv[5]) != "--both") return 1;
    int threads = std::stoi(argv[3]), passes = std::stoi(argv[4]);
    if (threads < 1 || passes < 1 || bins % passes) return 1;
    uint16_t little = 1;
    if (*reinterpret_cast<const uint8_t*>(&little) != 1) return 1;
    std::ifstream input(argv[1],std::ios::binary);
    std::array<uint64_t,3> header;
    read(input,header.data(),header.size());
    if (header != std::array<uint64_t,3>{limbs,numerator_count,exponent_count}) return 2;
    Value modulus;
    read(input,modulus.data(),modulus.size());
    std::vector<Value> numerators(numerator_count), denominators(exponent_count);
    std::vector<uint64_t> forward(exponent_count);
    read(input,numerators.data(),numerators.size());
    read(input,denominators.data(),denominators.size());
    read(input,forward.data(),forward.size());
    std::vector<Value> reverse_numerators, reverse_denominators;
    if (both) {
        reverse_numerators.resize(numerator_count);
        reverse_denominators.resize(exponent_count);
        read(input,reverse_numerators.data(),reverse_numerators.size());
        read(input,reverse_denominators.data(),reverse_denominators.size());
    }
    if (input.peek() != EOF || !(modulus[0]&1)) return 2;

    Limb inverse = 1;
    for (int i = 0; i < 6; ++i) inverse *= 2-modulus[0]*inverse;
    inverse = -inverse;
    std::ofstream output(argv[2],std::ios::binary);
    if (!output) return 2;
    omp_set_num_threads(threads);
    uint64_t distinct = 0, represented = 0;
    for (int pass = 0; pass < passes; ++pass) {
        unsigned first = bins*pass/passes, stop = bins*(pass+1)/passes;
        std::vector<Buckets> worker(threads);
        #pragma omp parallel
        {
            auto& local = worker[omp_get_thread_num()];
            for (unsigned b = first; b < stop; ++b)
                local[b].reserve(size_t(total)/(threads*bins)*103/100 + 2048);
            #pragma omp for schedule(static)
            for (unsigned j = 0; j < exponent_count; ++j) {
                for (unsigned i = 0; i < numerator_count; ++i) {
                    auto key = quotient_key(numerators[i],denominators[j],modulus,inverse);
                    uint32_t row = j*numerator_count+i;
                    bool possible_self_inverse = false;
                    if (both) {
                        auto reverse = quotient_key(reverse_numerators[i],reverse_denominators[j],modulus,inverse);
                        possible_self_inverse = (key == reverse);
                        key = std::min(key,reverse);
                    }
                    unsigned b = key >> 56;
                    if (b >= first && b < stop) {
                        local[b].push_back({key,row});
                        if (possible_self_inverse) local[b].push_back({key,total+row});
                    }
                }
            }
        }
        for (unsigned j = 0; !both && j < exponent_count; ++j) {
            auto append = [&](uint64_t key, uint32_t row) {
                unsigned b = key >> 56;
                if (b >= first && b < stop) worker[0][b].push_back({key,row});
            };
            append(forward[j],total+j);
            append(denominators[j][0],total+exponent_count+j);
        }
        std::array<std::vector<uint32_t>,bins> groups;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:distinct,represented)
        for (unsigned b = first; b < stop; ++b) {
            size_t size = 0;
            for (const auto& local : worker) size += local[b].size();
            std::vector<Record> sorted;
            sorted.reserve(size);
            for (auto& local : worker) {
                sorted.insert(sorted.end(),local[b].begin(),local[b].end());
                std::vector<Record>().swap(local[b]);
            }
            std::sort(sorted.begin(),sorted.end(),[](Record a, Record b){return a.key < b.key;});
            for (size_t begin=0; begin<sorted.size();) {
                size_t end=begin;
                unsigned raw=0;
                do { raw += sorted[end++].row < total; }
                while (end < sorted.size() && sorted[end].key == sorted[begin].key);
                if (raw) {
                    ++distinct;
                    represented += raw;
                    if (end-begin > 1) {
                        groups[b].push_back(uint32_t(end-begin));
                        for (size_t i=begin; i<end; ++i) groups[b].push_back(sorted[i].row);
                    }
                }
                begin=end;
            }
        }
        for (unsigned b=first; b<stop; ++b) {
            const auto& group=groups[b];
            output.write(reinterpret_cast<const char*>(group.data()),sizeof(uint32_t)*group.size());
        }
    }
    if (!output || represented != total) return 3;
    std::cout << represented << ' ' << distinct << '\n';
}
