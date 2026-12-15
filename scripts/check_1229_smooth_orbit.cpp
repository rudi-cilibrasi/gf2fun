// Prime counts and smooth counts on the quotient grid floor(2^42 / i).
// Build with c++ -O3 -std=c++17 check_1229_smooth_orbit.cpp -o smooth
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using Int = std::int64_t;
    constexpr Int y = 1 << 21, n = y*y;
    // small[x] is indexed by the argument. large[i] uses argument n/i.
    std::vector<Int> small(y+1), large(y+1);
    for (Int i = 1; i <= y; ++i) {
        small[i] = i-1;
        large[i] = n/i-1;
    }
    for (Int p = 2; p <= y; ++p) {
        Int before = small[p-1];
        if (small[p] == before) continue;
        Int last = std::min(y, n/(p*p));
        Int cut = std::min(last, y/p);
        for (Int i = 1; i <= cut; ++i)
            large[i] -= large[i*p]-before;
        for (Int i = cut+1; i <= last; ++i)
            large[i] -= small[n/(i*p)]-before;
        for (Int x = y; x >= p*p; --x)
            small[x] -= small[x/p]-before;
    }
    if (large[y] != small[y] || small[y] != 155611) return 1;
    std::cout << small[y] << ' ' << large[1] << '\n';
    for (Int i = 1; i <= 52*1024; ++i) {
        Int smooth = n/i;
        for (Int j = i; j <= y; j += i) smooth -= large[j]-small[y];
        std::cout << smooth << '\n';
    }
}
