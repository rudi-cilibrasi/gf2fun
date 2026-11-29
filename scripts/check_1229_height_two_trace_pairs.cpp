// Compare same-trace products and ratios in model (6,246) with every signed
// sparse-root Frobenius conjugate after projection by K. About 5 GiB RAM.
// Build with C++17, -O3 -march=native -fopenmp, NTL and GMP on x86-64/PCLMUL.
// Usage: trace-pairs signed.bin sparse.bin labels.bin [threads]
// signed.bin and labels.bin come from check_1229_height_two_norm_pairs.py.
// To obtain sparse.bin, build check_1229_quaternary_two_factor_search.cpp as
// norm-orbits, then run the following on the public normal-coordinate catalogue:
//   echo 173133339841270547077983545879981598507683789957774375153132143028455367987534620043953 | norm-orbits sparse all.bin sparse.bin
// The all.bin SHA-256 is in data/degree-1229-common-root-coordinates.json.
// sparse.bin SHA-256 is b12778b7bfa0c4933338c282425f4f745376bb7c3b00accf65160b3b97671aaa.
// See data/degree-1229-height-two-norm-pairs.json for the other two SHA-256s.
#define QUATERNARY_TWO_FACTOR_LIBRARY
#include "check_1229_quaternary_two_factor_search.cpp"
#include <atomic>
#include <charconv>
#include <cstdlib>

namespace {
constexpr size_t q = 1024, label_count = q * (q + 1) / 2, sparse_count = 2 * 319583;
constexpr size_t pair_count = q * (q - 1) / 2 + (q - 1) * (q / 2) * (q / 2 - 1) / 2;
constexpr size_t table_size = size_t(1) << 29;
static_assert(pair_count == 134348544 && 2 * pair_count < table_size);

template <typename T>
std::vector<T> read_bank(const char *name, size_t count) {
    std::ifstream in(name, std::ios::binary | std::ios::ate);
    if (!in || in.tellg() != std::streamoff(count * sizeof(T)))
        throw std::runtime_error(std::string("incorrect bank size: ") + name);
    std::vector<T> out(count);
    in.seekg(0);
    if (!in.read(reinterpret_cast<char *>(out.data()), count * sizeof(T)))
        throw std::runtime_error(std::string("cannot read bank: ") + name);
    return out;
}

// Store the complete 64-bit window, including zero. OpenMP completes all
// concurrent insertions before the read-only probes begin.
class WindowSet {
    std::vector<Word> slots = std::vector<Word>(table_size);
    std::atomic<bool> zero{false};

  public:
    void insert(Word key) {
        if (key == 0) {
            zero.store(true, std::memory_order_relaxed);
            return;
        }
        size_t i = hash_index(key) & (table_size - 1);
        for (;;) {
            Word old = __atomic_load_n(&slots[i], __ATOMIC_RELAXED);
            if (old == 0 &&
                __atomic_compare_exchange_n(&slots[i], &old, key, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED))
                return;
            if (old == key)
                return;
            i = (i + 1) & (table_size - 1);
        }
    }
    bool contains(Word key) const {
        if (key == 0)
            return zero.load(std::memory_order_relaxed);
        size_t i = hash_index(key) & (table_size - 1);
        while (slots[i] && slots[i] != key)
            i = (i + 1) & (table_size - 1);
        return slots[i] == key;
    }
};

struct Candidate {
    Word key;
    size_t row;
    int shift;
};

CyclicValue full_product(const CyclicValue &a, const CyclicValue &b, const GF2XModulus &field) {
    return canonical(MulMod(as_polynomial(a) % cyclotomic, as_polynomial(b) % cyclotomic, field));
}

void compare(const char *norm_file, const char *sparse_file, const char *label_file) {
    const auto labels = read_bank<uint32_t>(label_file, label_count);
    if (!std::is_sorted(labels.begin(), labels.end()) ||
        std::adjacent_find(labels.begin(), labels.end()) != labels.end() || labels.back() >= q*q)
        throw std::runtime_error("invalid trace/norm labels");
    // For trace zero, m ranges over F_1024. Each nonzero trace has 512 labels.
    std::array<size_t,q+1> start{};
    for (size_t s = 0; s < q; ++s) {
        start[s+1] = std::lower_bound(labels.begin(), labels.end(), (s+1)*q) - labels.begin();
        if (start[s+1] - start[s] != (s == 0 ? q : q/2))
            throw std::runtime_error("incorrect number of labels at trace " + std::to_string(s));
    }
    const auto norms = read_bank<CyclicValue>(norm_file, 2 * label_count);
    const auto sparse_roots = read_bank<CyclicValue>(sparse_file, sparse_count);
    for (int j = 0, inverse = 1; j < n; ++j, inverse = (inverse * ((p+1)/2)) % p)
        for (int k = 0; k < 64; ++k)
            window_positions[j][k] = ((k+1)*inverse) % p;
    std::vector<Window> windows(norms.size());
#pragma omp parallel for
    for (size_t i = 0; i < norms.size(); ++i)
        windows[i] = window(norms[i]);

    WindowSet set;
    size_t pairs = 0;
#pragma omp parallel for schedule(dynamic,1) reduction(+ : pairs)
    for (size_t s = 0; s < q; ++s) {
        for (size_t i = start[s]; i < start[s+1]; ++i)
            for (size_t j = i+1; j < start[s+1]; ++j) {
                set.insert(product_window(norms[i], windows[j]));
                set.insert(product_window(norms[i], windows[j+label_count]));
                ++pairs;
            }
    }
    if (pairs != pair_count)
        throw std::runtime_error("incorrect total number of same-trace pairs");
    std::cout << "pairs " << pairs << " products " << 2*pairs << std::endl;

    const GF2XModulus field(cyclotomic);
    for (size_t s : {size_t(0), q-1}) {
        const size_t i = start[s], j = start[s+1]-1;
        if (full_product(norms[j], norms[j+label_count], field) != canonical(GF2X(1)))
            throw std::runtime_error("signed bank inverse control failed");
        for (size_t right : {j, j+label_count}) {
            const auto value = full_product(norms[i], norms[right], field);
            const auto planted = frobenius(value, 105);
            const Word key = orbit_window(planted, n-105);
            if (frobenius(planted, n-105) != value || product_window(norms[i], windows[right]) != key ||
                !set.contains(key))
                throw std::runtime_error("planted product, ratio or Frobenius control failed");
        }
    }

    std::vector<Candidate> candidates;
    size_t probes = 0;
#pragma omp parallel for schedule(dynamic,64) reduction(+ : probes)
    for (size_t i = 0; i < sparse_roots.size(); ++i) {
        for (int j = 0; j < n; ++j) {
            const Word key = orbit_window(sparse_roots[i],j);
            if (set.contains(key)) {
#pragma omp critical
                candidates.push_back({key, i, j});
            }
        }
        probes += n;
    }
    if (probes != 785535014)
        throw std::runtime_error("incorrect sparse orbit count");
    std::cout << "target orbit windows " << probes << " candidate keys " << candidates.size() << std::endl;
    size_t matches = 0;
    for (const auto &hit : candidates) {
        const auto target = frobenius(sparse_roots[hit.row], hit.shift);
        size_t replays = 0;
#pragma omp parallel for schedule(dynamic,1) reduction(+ : replays,matches)
        for (size_t s = 0; s < q; ++s) {
            for (size_t i = start[s]; i < start[s+1]; ++i)
                for (size_t j = i+1; j < start[s+1]; ++j)
                    for (size_t right : {j, j+label_count}) {
                        if (product_window(norms[i], windows[right]) != hit.key)
                            continue;
                        ++replays;
                        if (full_product(norms[i], norms[right], field) == target) {
                            ++matches;
#pragma omp critical
                            std::cout << "match " << labels[i] << " " << labels[j] << " "
                                      << (right == j ? "product" : "ratio") << " " << hit.row
                                      << " " << hit.shift << "\n";
                        }
                    }
        }
        if (!replays)
            throw std::runtime_error("candidate key missing from full replay");
    }
    std::cout << "exact matches " << matches << "\n";
    if (matches)
        throw std::runtime_error("unexpected same-trace sparse equality");
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "usage: trace-pairs signed.bin sparse.bin labels.bin [threads]\n";
        return 2;
    }
    try {
        int threads = std::getenv("OMP_NUM_THREADS") ? omp_get_max_threads() : 2;
        if (argc == 5) {
            std::string arg(argv[4]);
            auto result = std::from_chars(arg.data(), arg.data()+arg.size(), threads);
            if (result.ec != std::errc{} || result.ptr != arg.data()+arg.size() || threads < 1)
                throw std::invalid_argument("expected positive thread count");
        }
        omp_set_num_threads(threads);
        compare(argv[1], argv[2], argv[3]);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
