// Enumerate normalized multiples of weight at most four by a linear projection
// of each binary polynomial quotient. The Python driver tests every hit exactly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Word = std::uint64_t;
using Taps = std::array<int, 3>;
using Hit = std::array<int, 3>;

Word next_word(Word& state) {
    Word x = (state += UINT64_C(0x9e3779b97f4a7c15));
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

class Search {
    std::vector<Word> tags;
    std::array<Word, 1024> filter;
    std::unordered_multimap<Word, int> targets;
public:
    explicit Search(int limit) : tags(limit + 1) { targets.reserve(limit); }

    std::vector<Hit> run(int n, const Taps& tap) {
        const int limit = static_cast<int>(tags.size()) - 1;
        Word state = UINT64_C(89122337309);
        std::fill(filter.begin(), filter.end(), 0);
        targets.clear();
        for (int j = 0; j < n; ++j) tags[j] = next_word(state);
        std::vector<Hit> hits;
        for (int c = n; c <= limit; ++c) {
            const int t = c - n;
            tags[c] = tags[t] ^ tags[t + tap[0]] ^ tags[t + tap[1]] ^ tags[t + tap[2]];
            const Word target = tags[0] ^ tags[c];
            const unsigned high = target >> 48;
            filter[high >> 6] |= Word(1) << (high & 63);
            targets.emplace(target, c);
            if (target == 0 && (c & 1)) hits.push_back({0, 0, c});
        }
        auto check = [&](int a, int b, Word value) {
            const unsigned high = value >> 48;
            if (!(filter[high >> 6] & (Word(1) << (high & 63)))) return;
            auto [begin, end] = targets.equal_range(value);
            for (auto it = begin; it != end; ++it) {
                const int c = it->second;
                if (b < c && ((a | b | c) & 1)) hits.push_back({a, b, c});
            }
        };
        for (int b = 1; b < limit; ++b) check(0, b, tags[b]);
        for (int a = 1; a < limit; ++a)
            for (int b = a + 1; b < limit; ++b)
                check(a, b, tags[a] ^ tags[b]);
        return hits;
    }
};
}

int main() {
    int n, limit;
    if (!(std::cin >> n >> limit) || n < 4 || n > limit)
        throw std::runtime_error("invalid degree or search limit");
    std::vector<Taps> rows;
    Taps tap;
    while (std::cin >> tap[0] >> tap[1] >> tap[2]) {
        if (!(0 < tap[0] && tap[0] < tap[1] && tap[1] < tap[2] && tap[2] < n))
            throw std::runtime_error("invalid pentanomial");
        rows.push_back(tap);
    }
    if (!std::cin.eof() || rows.empty()) throw std::runtime_error("invalid input");
    std::vector<std::vector<Hit>> hits(rows.size());
    #pragma omp parallel
    {
        Search search(limit);
        #pragma omp for schedule(dynamic, 4)
        for (std::size_t i = 0; i < rows.size(); ++i) hits[i] = search.run(n, rows[i]);
    }
    for (std::size_t i = 0; i < rows.size(); ++i)
        for (auto [a, b, c] : hits[i]) std::cout << i << ' ' << a << ' ' << b << ' ' << c << '\n';
    std::cout << "checked " << rows.size() << '\n';
}
