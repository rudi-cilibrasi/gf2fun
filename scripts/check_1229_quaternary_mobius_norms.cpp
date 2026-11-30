// Compile with the same flags and libraries as check_1229_quaternary_two_factor_search.cpp.
#define QUATERNARY_TWO_FACTOR_LIBRARY
#include "check_1229_quaternary_two_factor_search.cpp"
#include "sparse_orbit_directory_1229.hpp"

namespace {
std::vector<CyclicValue> read_values(const char *name, size_t expected) {
    std::ifstream in(name, std::ios::binary | std::ios::ate);
    if (!in || in.tellg() != std::streamoff(expected * sizeof(CyclicValue)))
        throw std::runtime_error(std::string("wrong packed field file: ") + name);
    std::vector<CyclicValue> result(expected);
    in.seekg(0);
    if (!in.read(reinterpret_cast<char *>(result.data()), expected * sizeof(CyclicValue)))
        throw std::runtime_error("short field file");
    return result;
}

CyclicValue multiply(const CyclicValue &a, const CyclicValue &b, const GF2XModulus &field) {
    return canonical(MulMod(as_polynomial(a) % cyclotomic, as_polynomial(b) % cyclotomic, field));
}

void positive_controls(const SparseDirectory &directory, const std::vector<CyclicValue> &sparse,
                       const std::vector<CyclicValue> &base, int m) {
    GF2XModulus field(cyclotomic);
    if (base[0] != canonical(GF2X(1)) || base[1] != base[0])
        throw std::runtime_error("the two infinity values must equal one");
    for (size_t k = 0; k < 100; ++k) {
        size_t i = (k * 104729 + m) % (base.size() / 2);
        if (multiply(base[2*i], base[2*i+1], field) != base[0])
            throw std::runtime_error("endpoint-inverse control failed");
        size_t row = (k * 47057 + 1234) % sparse.size();
        int shift = (k * 73 + 137) % n;
        auto target = frobenius(sparse[row], shift);
        auto numerator = multiply(target, base[2*i], field);
        auto fingerprint = product_window(numerator, window(base[2*i+1]));
        if (fingerprint != orbit_window(target, 0) || !directory.possible(hash_index(fingerprint))
            || multiply(numerator, base[2*i+1], field) != target)
            throw std::runtime_error("planted quotient control failed");
        if (k < 2) {
            auto hits = directory.exact(target);
            if (std::find(hits.begin(), hits.end(), std::make_pair(row,shift)) == hits.end())
                throw std::runtime_error("exact planted Frobenius root missing");
        }
    }
}

void scan_pairs(const SparseDirectory &directory, const std::vector<CyclicValue> &base, int m, bool product) {
    const size_t count = base.size() / 2;
    const int sign = product ? 0 : 1;
    std::vector<Window> right(count);
    for (size_t j = 0; j < count; ++j)
        right[j] = window(base[2*j + sign]);
    size_t probes = 0, filters = 0, hits = 0;
    double started = now();
    // One right-operand tile fits in private cache. Batch independent
    // directory lookups so their random memory accesses can overlap.
    constexpr size_t tile = 256, batch = 32;
#pragma omp parallel reduction(+ : probes, filters, hits)
    {
        GF2XModulus field(cyclotomic);
#pragma omp for schedule(dynamic, 1)
        for (size_t first = 0; first < count; first += tile) {
            const size_t end = std::min(first + tile, count);
            for (size_t i = 0; i < end; ++i) {
                const size_t begin = std::max(first, i + (product ? 0 : 1));
                if (begin >= end)
                    continue;
                probes += end - begin;
                for (size_t j = begin; j < end; j += batch) {
                    const size_t stop = std::min(j + batch, end);
                    Word hashes[batch];
                    for (size_t k = j; k < stop; ++k) {
                        hashes[k-j] = hash_index(product_window(base[2*i], right[k]));
                        directory.prefetch(hashes[k-j]);
                    }
                    for (size_t k = j; k < stop; ++k) {
                        if (!directory.possible(hashes[k-j]))
                            continue;
                        ++filters;
                        auto full = multiply(base[2*i], base[2*k+sign], field);
                        for (auto [row, shift] : directory.exact(full)) {
                            ++hits;
#pragma omp critical
                            std::cout << "match " << m << " " << product << " " << i << " " << k
                                      << " " << row << " " << shift << std::endl;
                        }
                    }
                }
            }
        }
    }
    size_t expected = count * (product ? count + 1 : count - 1) / 2;
    if (probes != expected)
        throw std::runtime_error("pair traversal incomplete");
    std::cout << "complete " << m << " " << product << " " << probes << " " << filters << " " << hits << std::endl;
    std::cerr << "m=" << m << " " << (product ? "products" : "quotients") << " in " << now()-started << " s\n";
}
} // namespace

#ifndef QUATERNARY_MOBIUS_NORMS_LIBRARY
int main(int argc, char **argv) {
    if (argc != 5)
        throw std::invalid_argument("usage: backend SPARSE M9 M10 quotients|both, or backend generic SPARSE SIGNED quotients|products|both");
    const bool generic = std::string(argv[1]) == "generic";
    const std::string mode = argv[4];
    if (mode != "both" && mode != "quotients" && !(generic && mode == "products"))
        throw std::invalid_argument("invalid mode");
    auto sparse = read_values(argv[generic ? 2 : 1], 639166);
    SparseDirectory directory(sparse);
    auto identity = canonical(GF2X(1));
    for (auto [row, shift] : directory.exact(identity))
        std::cout << "identity " << row << " " << shift << std::endl;
    std::cout << "identity-checked" << std::endl;
    if (generic) {
        std::ifstream input(argv[3], std::ios::binary | std::ios::ate);
        const auto bytes = input.tellg();
        if (!input || bytes <= 0 || size_t(bytes) % (2*sizeof(CyclicValue)))
            throw std::runtime_error("generic input needs complete signed pairs");
        auto values = read_values(argv[3], size_t(bytes)/sizeof(CyclicValue));
        positive_controls(directory, sparse, values, 0);
        if (mode != "products")
            scan_pairs(directory, values, 0, false);
        if (mode != "quotients")
            scan_pairs(directory, values, 0, true);
        return 0;
    }
    for (int product = 0; product <= (mode == "both"); ++product) {
        for (int m : {9, 10}) {
            auto values = read_values(argv[m-7], 2*(m == 9 ? 29145UL : 104969UL));
            positive_controls(directory, sparse, values, m);
            scan_pairs(directory, values, m, product);
        }
    }
}
#endif
