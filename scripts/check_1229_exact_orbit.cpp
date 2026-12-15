// Count smooth integers on the quotient grid. Compile with c++ -O3 -std=c++17.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using Int = std::int64_t;
    constexpr Int y = 1LL << 29, n = 1LL << 44, root = 1LL << 22;
    std::vector<Int> small(root+1), large(root+1);
    for (Int i = 1; i <= root; ++i) {
        small[i] = i-1;
        large[i] = n/i-1;
    }
    for (Int p = 2; p <= root; ++p) {
        Int before = small[p-1];
        if (small[p] == before) continue;
        Int last = std::min(root, n/(p*p));
        Int cut = std::min(last, root/p);
        for (Int i = 1; i <= cut; ++i)
            large[i] -= large[i*p]-before;
        for (Int i = cut+1; i <= last; ++i)
            large[i] -= small[n/(i*p)]-before;
        for (Int x = root; x >= p*p; --x)
            small[x] -= small[x/p]-before;
    }
    if (large[root] != small[root]) return 1;
    std::cout << large[n/y] << ' ' << large[1] << '\n';
    for (Int i = 1; i <= n/y; ++i) {
        Int smooth = n/i;
        for (Int j = i; j <= n/y; j += i) smooth -= large[j]-large[n/y];
        std::cout << smooth << '\n';
    }
}
