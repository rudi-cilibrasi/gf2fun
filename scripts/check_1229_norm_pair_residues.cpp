// Compare targets with signed products of independently conjugated norms
// using exact logarithms modulo the three-prime product (104 bits).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
namespace {
using U = __uint128_t;
constexpr int n = 1229, p = 36871;
struct Shift {
    int step, sign;
};
struct Entry {
    int key, step, sign;
};
struct Hash {
    size_t operator()(U v) const { return uint64_t(v) ^ uint64_t(v >> 64); }
};
U integer(std::string s) {
    if (s.empty() || s.size() > 33)
        throw std::invalid_argument("unexpected residue width");
    U x = 0;
    for (char c : s) {
        if (c < '0' || c > '9')
            throw std::invalid_argument("noninteger");
        x = 10 * x + c - '0';
    }
    return x;
}
U add(U a, U b, U m) {
    a += b;
    return a >= m ? a - m : a;
}
U neg(U a, U m) { return a ? m - a : 0; }
using Orbit = std::array<U, n>;
Orbit orbit(U x, U m) {
    Orbit a;
    for (auto &v : a) {
        v = x;
        x = add(x, x, m);
    }
    if (x != a.front())
        throw std::logic_error("incomplete Frobenius orbit");
    return a;
}
} // namespace
int main() {
    int count, targets;
    std::string s;
    if (!(std::cin >> s >> count >> targets) || count < 1 || targets < 1)
        return 2;
    const U modulus = integer(s);
    if (modulus % p || modulus == 0)
        return 2;
    std::array<Shift, p> shifts{};
    for (int i = 1; i < p; ++i)
        if (!shifts[i].sign) {
            int x = i;
            for (int t = 0; t < n; ++t) {
                if (shifts[x].sign || shifts[p - x].sign)
                    return 3;
                shifts[x] = {(n - t) % n, 1};
                shifts[p - x] = {(n - t) % n, -1};
                x = 2 * x % p;
            }
        }
    // Large keys use one representative per signed orbit. A zero at p has
    // no preferred rotation, so index every signed shift of those few keys.
    std::unordered_multimap<U, Entry, Hash> index;
    std::vector<uint64_t> filter(1 << 16); // 2^22 low-bit buckets
    auto insert = [&](U value, Entry entry) {
        uint32_t b = uint32_t(value) & ((1 << 22) - 1);
        filter[b >> 6] |= uint64_t(1) << (b & 63);
        index.emplace(value, entry);
    };
    std::vector<U> base(count);
    for (int b = 0; b < count; ++b) {
        if (!(std::cin >> s) || (base[b] = integer(s)) >= modulus)
            return 2;
        auto values = orbit(base[b], modulus);
        auto sh = shifts[base[b] % p];
        if (sh.sign) {
            U value = values[sh.step];
            insert(sh.sign < 0 ? neg(value, modulus) : value, {b, sh.step, sh.sign});
        } else {
            for (int i = 0; i < n; ++i) {
                insert(values[i], {b, i, 1});
                insert(neg(values[i], modulus), {b, i, -1});
            }
        }
    }
    for (int target = 0; target < targets; ++target) {
        if (!(std::cin >> s))
            return 2;
        auto rot = orbit(integer(s), modulus);
        std::array<int, n> small;
        for (int t = 0; t < n; ++t)
            small[t] = rot[t] % p;
        auto doubled = std::vector<U>(rot.begin(), rot.end());
        doubled.insert(doubled.end(), rot.begin(), rot.end());
        long long hits = 0;
#pragma omp parallel for schedule(static) reduction(+ : hits)
        for (int b = 0; b < count; ++b) {
            auto vals = orbit(base[b], modulus);
            int bp = base[b] % p;
            for (int sg : {1, -1})
                for (int t = 0; t < n; ++t) {
                    int d = small[t] + sg * bp;
                    if (d < 0)
                        d += p;
                    else if (d >= p)
                        d -= p;
                    auto sh = shifts[d];
                    if (!sh.sign)
                        sh = {0, 1};
                    U x = doubled[t + sh.step], y = vals[sh.step];
                    U z = sg > 0 ? add(x, y, modulus) : add(x, neg(y, modulus), modulus);
                    if (sh.sign < 0)
                        z = neg(z, modulus);
                    uint32_t bit = uint32_t(z) & ((1 << 22) - 1);
                    if (!(filter[bit >> 6] & (uint64_t(1) << (bit & 63))))
                        continue;
                    auto range = index.equal_range(z);
                    for (auto it = range.first; it != range.second; ++it) {
                        auto a = it->second;
                        // target*2^t + sg*B = (a.sign*sh.sign)*2^(a.step-sh.step)*A.
                        ++hits;
#pragma omp critical
                        std::cout << "MATCH " << target << ' ' << t << ' ' << b << ' ' << sg << ' '
                                  << a.key << ' ' << (a.step - sh.step + n) % n << ' '
                                  << a.sign * sh.sign << '\n';
                    }
                }
        }
        std::cout << "TARGET " << target << " COMPARISONS " << 2LL * n * count << " MATCHES " << hits
                  << std::endl;
    }
    if (std::cin >> s)
        return 2;
}
