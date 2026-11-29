#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <limits>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
// Build with C++17, -O3 -march=native -fopenmp, NTL and GMP.
// The Python driver prepares the field inputs and checks every reported equality.
namespace {
using namespace NTL;
using Word = unsigned long;
static_assert(sizeof(Word) == 8, "the coordinate archive uses 64-bit little-endian words");
constexpr int n = 1229, p = 2 * n + 1, word_count = (p + 63) / 64;
using CyclicValue = std::array<Word, word_count>;
using NormalCoordinates = std::array<Word, 20>;
using Window = std::array<Word, word_count + 1>;
GF2X binary(const ZZ &x) {
    if (x < 0)
        throw std::invalid_argument("negative binary coefficient mask");
    std::vector<unsigned char> b(NumBytes(x));
    BytesFromZZ(b.data(), x, b.size());
    return GF2XFromBytes(b.data(), b.size());
}
GF2X phi() {
    GF2X f;
    for (int i = 0; i < p; ++i)
        SetCoeff(f, i);
    return f;
}
const GF2X cyclotomic = phi();
// Pick the unique representative with vanishing constant coefficient modulo Phi_2459.
CyclicValue canonical(GF2X x) {
    if (IsOne(coeff(x, 0)))
        x += cyclotomic;
    CyclicValue a{};
    BytesFromGF2X((unsigned char *)a.data(), x, sizeof(a));
    return a;
}
GF2X as_polynomial(const CyclicValue &x) {
    return GF2XFromBytes((const unsigned char *)x.data(), sizeof(x));
}
int get(const CyclicValue &a, int k) { return (a[k >> 6] >> (k & 63)) & 1; }
void set(CyclicValue &a, int k) { a[k >> 6] |= 1UL << (k & 63); }
GF2X from_normal_basis(const NormalCoordinates &a) {
    GF2X g;
    int k = 1;
    for (int i = 0; i < n; i++, k = k * 2 % p)
        if ((a[i >> 6] >> (i & 63)) & 1) {
            SetCoeff(g, k);
            SetCoeff(g, p - k);
        }
    return g;
}
CyclicValue frobenius(const CyclicValue &a, int j) {
    CyclicValue b{};
    int s = PowerMod(2L, j, p);
    for (int k = 1; k <= n; k++)
        if (get(a, k)) {
            int t = (k * s) % p;
            set(b, t);
            set(b, p - t);
        }
    return b;
}
std::array<std::array<unsigned short, 64>, n> window_positions;
Word orbit_window(const CyclicValue &a, int j) {
    Word h = 0;
    for (int k = 0; k < 64; k++)
        h |= Word(get(a, window_positions[j][k])) << k;
    return h;
}
Window window(const CyclicValue &a) {
    Window out{};
    for (int i = 0; i <= word_count; i++) {
        int k = (1 - i * 64 + p * 2) % p;
        Word v = 0;
        for (int j = 0; j < 64; j++) {
            v |= Word(get(a, k)) << j;
            if (++k == p)
                k = 0;
        }
        out[i] = v;
    }
    return out;
}
// The 64 coefficients at Z,...,Z^64 of the cyclic product. For word h of
// the left factor the right-hand windows start at 1-64h and 1-64(h+1).
// Contributions use the low and high halves of the carryless products.
Word product_window(const CyclicValue &a, const Window &b) {
    __m128i lo{}, hi{};
    for (int i = 0; i < word_count; i++) {
        auto x = _mm_cvtsi64_si128(a[i]);
        auto y = _mm_loadu_si128((const __m128i *)&b[i]);
        lo ^= _mm_clmulepi64_si128(x, y, 0);
        hi ^= _mm_clmulepi64_si128(x, y, 16);
    }
    return _mm_cvtsi128_si64(lo) ^ _mm_extract_epi64(hi, 1);
}
Word hash_index(Word k) {
    k ^= k >> 30;
    k *= 0xbf58476d1ce4e5b9UL;
    k ^= k >> 27;
    k *= 0x94d049bb133111ebUL;
    return k ^ (k >> 31);
}
double now() { return omp_get_wtime(); }
void prepare(const char *source, const char *dest) {
    std::ifstream in(source);
    std::ofstream out(dest, std::ios::binary);
    ZZ generator, K, e, mask;
    long N;
    in >> generator >> K >> N;
    if (!in || N < 1 || K <= 1 || generator <= 1)
        throw std::runtime_error("header");
    auto G = power2_ZZ(n) - 1, C = G / K;
    if (C * K != G || GCD(C, K) != 1)
        throw std::runtime_error("incorrect group decomposition");
    GF2XModulus f(cyclotomic);
    auto a = PowerMod(binary(generator) % cyclotomic, K, f);
    if (!IsOne(PowerMod(a, C, f)))
        throw std::runtime_error("generator projection");
    std::vector<ZZ> exponents;
    for (int i = 0; i < N; i++) {
        in >> mask >> e;
        if (mask < 1 || e < 0 || e >= G)
            throw std::runtime_error("invalid logarithm input");
        exponents.push_back(e % C);
    }
    if (!in)
        throw std::runtime_error("short input");
    using Table = std::array<GF2X, 256>;
    std::vector<Table> table((NumBits(C) + 7) / 8);
    for (auto &row : table) {
        set(row[0]);
        for (int j = 1; j < 256; j++)
            row[j] = MulMod(row[j - 1], a, f);
        a = MulMod(row.back(), a, f);
    }
    std::vector<CyclicValue> packed(2 * N);
    double started = now();
#pragma omp parallel
    {
        GF2XModulus mod(cyclotomic);
#pragma omp for schedule(dynamic, 32)
        for (int i = 0; i < N; i++) {
            GF2X z(1);
            std::vector<unsigned char> bytes(table.size());
            BytesFromZZ(bytes.data(), exponents[i], bytes.size());
            for (size_t k = 0; k < bytes.size(); k++)
                if (bytes[k])
                    MulMod(z, z, table[k][bytes[k]], mod);
            packed[2 * i] = canonical(z);
            packed[2 * i + 1] = canonical(InvMod(z, cyclotomic));
        }
    }
    out.write((const char *)packed.data(), packed.size() * sizeof(CyclicValue));
    std::cerr << "prepared " << N << " signed pairs in " << now() - started << " seconds\n";
}
void sparse(const char *input, const char *output) {
    std::ifstream in(input, std::ios::binary | std::ios::ate);
    if (!in)
        throw std::runtime_error("cannot open input catalogue");
    size_t bytes = in.tellg();
    if (bytes != 319583 * 2 * sizeof(NormalCoordinates))
        throw std::runtime_error("wrong sparse catalogue length");
    in.seekg(0);
    std::vector<NormalCoordinates> pairs(2 * 319583);
    in.read((char *)pairs.data(), bytes);
    std::vector<CyclicValue> values(pairs.size());
    ZZ K;
    std::cin >> K;
    double started = now();
#pragma omp parallel
    {
        GF2XModulus f(cyclotomic);
#pragma omp for schedule(dynamic, 64)
        for (size_t i = 0; i < pairs.size(); i += 2) {
            GF2X r = from_normal_basis(pairs[i]) % cyclotomic,
                 inv = from_normal_basis(pairs[i + 1]) % cyclotomic;
            if (!IsOne(MulMod(r, inv, f)))
                throw std::runtime_error("sparse inverse check");
            GF2X rk = PowerMod(r, K, f);
            values[i] = canonical(rk);
            values[i + 1] = canonical(InvMod(rk, cyclotomic));
        }
    }
    std::ofstream out(output, std::ios::binary);
    out.write((const char *)values.data(), values.size() * sizeof(CyclicValue));
    std::cerr << "projected " << values.size() << " sparse roots in " << now() - started << " seconds\n";
}
void scan(const char *packed, const char *targets_path, const char *probe_file = nullptr) {
    std::ifstream in(packed, std::ios::binary | std::ios::ate);
    if (!in)
        throw std::runtime_error("cannot open input catalogue");
    size_t bytes = in.tellg();
    if (!bytes || bytes % sizeof(CyclicValue))
        throw std::runtime_error("input length");
    in.seekg(0);
    std::vector<CyclicValue> base(bytes / sizeof(CyclicValue));
    in.read((char *)base.data(), bytes);
    if (!in)
        throw std::runtime_error("input data");
    const size_t count = base.size() * n;
    size_t capacity = 1;
    while (capacity * 0.74 < count)
        capacity *= 2;
    if (count >= UINT32_MAX)
        throw std::runtime_error("reference size");
    for (int j = 0, inv = 1; j < n; j++, inv = (inv * ((p + 1) / 2)) % p)
        for (int k = 0; k < 64; k++)
            window_positions[j][k] = ((k + 1) * inv) % p;
    double started = now();
    std::vector<Word> keys(capacity);
    std::vector<uint32_t> references(capacity);
#pragma omp parallel for schedule(dynamic, 8)
    for (size_t i = 0; i < base.size(); i++) {
        for (int j = 0; j < n; j++) {
            Word hash = orbit_window(base[i], j);
            size_t pos = hash_index(hash) & (capacity - 1);
            uint32_t entry = 1 + i * n + j, empty = 0;
            while (!__atomic_compare_exchange_n(&references[pos], &empty, entry, false, __ATOMIC_RELAXED,
                                                __ATOMIC_RELAXED)) {
                pos = (pos + 1) & (capacity - 1);
                empty = 0;
            }
            keys[pos] = hash;
        }
    }
    std::cerr << "index " << count << " in " << now() - started << " seconds\n";
    std::vector<CyclicValue> other;
    if (probe_file) {
        std::ifstream src(probe_file, std::ios::binary | std::ios::ate);
        if (!src)
            throw std::runtime_error("cannot open probe catalogue");
        size_t len = src.tellg();
        if (!len || len % sizeof(CyclicValue))
            throw std::runtime_error("probe length");
        src.seekg(0);
        other.resize(len / sizeof(CyclicValue));
        src.read((char *)other.data(), len);
        if (!src)
            throw std::runtime_error("probe data");
    }
    const auto &probes = probe_file ? other : base;
    GF2XModulus f(cyclotomic);
    std::ifstream targets(targets_path);
    ZZ K, index;
    targets >> K;
    if (!targets || K < 1)
        throw std::runtime_error("invalid target header");
    std::string label;
    while (targets >> label >> index) {
        CyclicValue target = canonical(PowerMod(binary(index) % cyclotomic, K, f));
        std::vector<CyclicValue> all(n);
        std::vector<Window> windows(n);
        for (int j = 0; j < n; j++) {
            all[j] = frobenius(target, j);
            windows[j] = window(all[j]);
        }
        for (int i = 0; i < 80; i++) {
            size_t r = (i * 104729UL) % base.size();
            int j = i * 43 % n;
            auto actual = canonical(
                MulMod(as_polynomial(all[j]) % cyclotomic, as_polynomial(base[r]) % cyclotomic, f));
            if (orbit_window(actual, 0) != product_window(base[r], windows[j]))
                throw std::runtime_error("product fingerprint");
            if (orbit_window(base[r], j) != orbit_window(frobenius(base[r], j), 0))
                throw std::runtime_error("orbit fingerprint");
        }
        long hits = 0, collisions = 0;
        started = now();
#pragma omp parallel
        {
            GF2XModulus field(cyclotomic);
#pragma omp for schedule(dynamic, 4) reduction(+ : hits, collisions)
            for (size_t i = 0; i < probes.size(); i++)
                for (int j = 0; j < n; j++) {
                    Word hash = product_window(probes[i], windows[j]);
                    size_t k = hash_index(hash) & (capacity - 1);
                    for (; references[k]; k = (k + 1) & (capacity - 1))
                        if (keys[k] == hash) {
                            auto full = canonical(MulMod(as_polynomial(probes[i]) % cyclotomic,
                                                         as_polynomial(all[j]) % cyclotomic, field));
                            // A 64-bit orbit_window is only a filter. Compare the complete field
                            // elements.
                            auto id = references[k] - 1;
                            if (full != frobenius(base[id / n], id % n)) {
                                collisions++;
                                continue;
                            }
                            hits++;
#pragma omp critical
                            {
                                std::cout << label << " " << j << " " << i << " " << id / n << " "
                                          << id % n << "\n";
                            }
                        }
                }
        }
        std::cout.flush();
        std::cerr << label << " " << probes.size() * n << " probes " << hits << " matches " << collisions
                  << " hash collisions in " << now() - started << " seconds\n";
    }
}
} // namespace

#ifndef QUATERNARY_TWO_FACTOR_LIBRARY
int main(int argc, char **argv) {
    if (argc < 2)
        return 1;
    const std::string mode = argv[1];
    if (argc != 4 && !(argc == 5 && mode == "scan"))
        return 1;
    if (std::string(argv[1]) == "prepare")
        prepare(argv[2], argv[3]);
    else if (std::string(argv[1]) == "sparse")
        sparse(argv[2], argv[3]);
    else if (std::string(argv[1]) == "scan")
        scan(argv[2], argv[3], argc == 5 ? argv[4] : nullptr);
    else
        return 1;
}
#endif
