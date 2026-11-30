#pragma once

namespace {
// A nonempty 32-bit tag and its initial slot are lossy. Every potential
// equality proceeds to an exact field comparison. Duplicate tags may share
// a slot because verification independently visits all candidate orbits.
class SparseDirectory {
    const size_t size;
    const unsigned shift;
    std::vector<uint32_t> table;
    std::vector<Word> minima;
    const std::vector<CyclicValue> &roots;

    size_t home(Word hash) const { return hash >> shift; }
    static uint32_t tag(Word hash) { return uint32_t(hash) | 1; }

public:
    explicit SparseDirectory(const std::vector<CyclicValue> &sparse, bool wide = false)
        : size(size_t(1) << (wide ? 31 : 30)), shift(wide ? 33 : 34), table(size), minima(sparse.size()), roots(sparse) {
        for (int j = 0, inv = 1; j < n; j++, inv = inv * ((p + 1) / 2) % p)
            for (int k = 0; k < 64; k++)
                window_positions[j][k] = (k + 1) * inv % p;
        double started = now();
#pragma omp parallel for schedule(dynamic, 8)
        for (size_t i = 0; i < sparse.size(); ++i) {
            Word least = ~Word(0);
            for (int j = 0; j < n; ++j) {
                Word fingerprint = orbit_window(sparse[i], j);
                least = std::min(least, fingerprint);
                Word hash = hash_index(fingerprint);
                size_t pos = home(hash);
                uint32_t value = tag(hash), empty = 0;
                while (!__atomic_compare_exchange_n(&table[pos], &empty, value, false,
                                                     __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                    if (empty == value)
                        break;
                    pos = (pos + 1) & (size - 1);
                    empty = 0;
                }
            }
            minima[i] = least;
        }
        std::cerr << "indexed " << sparse.size() * n << " conjugates in " << now()-started << " s\n";
    }

    void prefetch(Word hash) const { __builtin_prefetch(&table[home(hash)], 0, 0); }

    bool possible(Word hash) const {
        size_t pos = home(hash);
        const uint32_t value = tag(hash);
        for (; table[pos]; pos = (pos + 1) & (size - 1))
            if (table[pos] == value)
                return true;
        return false;
    }

    std::vector<std::pair<size_t,int>> exact(const CyclicValue &target) const {
        Word smallest = ~Word(0);
        for (int j = 0; j < n; ++j)
            smallest = std::min(smallest, orbit_window(target, j));
        Word target_key = orbit_window(target, 0);
        std::vector<std::pair<size_t,int>> matches;
        for (size_t i = 0; i < roots.size(); ++i) {
            if (minima[i] != smallest)
                continue;
            for (int j = 0; j < n; ++j)
                if (orbit_window(roots[i], j) == target_key && frobenius(roots[i], j) == target)
                    matches.emplace_back(i, j);
        }
        return matches;
    }
};
}
