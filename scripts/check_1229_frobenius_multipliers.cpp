// Search for minimum-weight normalized multipliers, stopping at the first
// admissible product on each branch. Compile with -O3 -std=c++17 -fopenmp.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
constexpr int max_weight = 16;
using Terms = std::array<int, 5 * max_weight>;
using Choices = std::array<int, 10>;

struct Search {
    std::array<int, 5> support;
    int modulus, limit;
    std::array<int, max_weight> shifts{};

    int cancel(int exponent, int depth, Choices& choices, int count) const {
        for (int source : support) {
            int shift = exponent - source;
            if (shift <= 0) break;
            if (std::find(shifts.begin(), shifts.begin() + depth, shift) == shifts.begin() + depth
                && std::find(choices.begin(), choices.begin() + count, shift) == choices.begin() + count)
                choices[count++] = shift;
        }
        return count;
    }

    void descend(const int* product, int size, int depth) {
        // Each remaining shift can erase at most five currently occupied
        // exponents. Count how many lie outside the best possible two classes.
        int capacity = 5 * (limit - depth);
        if (size > capacity && modulus <= 256) {
            std::array<int, 256> frequency{};
            int zero = 0, most_odd = 0;
            for (int i = 0; i < size; ++i) {
                int residue = product[i] % modulus;
                if (residue == 0) ++zero;
                if (residue & 1) most_odd = std::max(most_odd, ++frequency[residue]);
            }
            if (size - zero - most_odd > capacity) return;
        }
        Choices best{};
        int count = 11, odd = -1;
        for (int i = 0; i < size; ++i) {
            int exponent = product[i];
            if (exponent % modulus == 0) continue;
            if ((exponent & 1) && (odd < 0 || (exponent - odd) % modulus == 0)) {
                odd = exponent;
                continue;
            }
            if (depth == limit) return;
            // An even exponent outside class zero must cancel. For incompatible
            // odd exponents at least one must cancel. Use the narrowest branch.
            Choices next{};
            int n = cancel(exponent, depth, next, 0);
            if (exponent & 1) n = cancel(odd, depth, next, n);
            if (n == 0) return;
            if (n < count) { best = next; count = n; }
        }
        if (count == 11) {
            auto ordered = shifts;
            std::sort(ordered.begin(), ordered.begin() + depth);
            char line[256];
            int pos = std::snprintf(line, sizeof(line), "%d %d %d %d", support[1], support[2],
                                    support[3], odd < 0 ? -1 : odd % modulus);
            for (int i = 0; i < depth; ++i)
                pos += std::snprintf(line + pos, sizeof(line) - pos, " %d", ordered[i]);
            std::puts(line);
            return;
        }
        for (int j = 0; j < count; ++j) {
            int shift = best[j], a = 0, b = 0, out = 0;
            Terms updated;
            // Add X^shift F in characteristic two by merging the sorted supports.
            while (a < size || b < 5) {
                if (b == 5 || (a < size && product[a] < shift + support[b]))
                    updated[out++] = product[a++];
                else if (a == size || product[a] > shift + support[b])
                    updated[out++] = shift + support[b++];
                else { ++a; ++b; }
            }
            shifts[depth] = shift;
            descend(updated.data(), out, depth + 1);
        }
    }
};
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int q = std::atoi(argv[1]), weight = std::atoi(argv[2]);
    if (q < 4 || (q & (q - 1)) || weight < 1 || weight > max_weight) return 2;
    std::vector<std::array<int, 5>> rows;
    int a, b, c, read;
    while ((read = std::scanf("%d%d%d", &a, &b, &c)) == 3) {
        if (!(0 < a && a < b && b < c && c < 1229)) return 2;
        rows.push_back({0, a, b, c, 1229});
    }
    if (read != EOF) return 2;
    #pragma omp parallel for schedule(dynamic, 256)
    for (std::size_t i = 0; i < rows.size(); ++i) {
        Search search{rows[i], q, weight};
        search.descend(search.support.data(), 5, 1);
    }
    std::printf("TOTAL %zu\n", rows.size());
}
