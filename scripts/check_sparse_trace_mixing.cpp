// g++ -std=c++17 -O3 -fopenmp scripts/check_sparse_trace_mixing.cpp -o /tmp/mixing
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>

using Wide = unsigned __int128;
constexpr int limit = 1000000;


uint64_t power(uint64_t a, int n, uint64_t r) {
    if (r > UINT32_MAX) {
        Wide b = 1, x = a;
        while (n) {
            if (n & 1) b = b * x % r;
            x = x * x % r;
            n >>= 1;
        }
        return b;
    }
    uint64_t b = 1;
    while (n) {
        if (n & 1) b = b * a % r;
        a = a * a % r;
        n >>= 1;
    }
    return b;
}

// An upper bound on the trace-one count is 1 + n*(k - good).
// For first tap 1 the trace-zero count is at most n*(k - good).
int reject(int n, int k, uint64_t r) {
    std::unordered_map<uint64_t, int> gcds;
    int good = 0;
    for (int j = 1; j <= (n-1)/2; j += 2) {
        int& d = gcds[power(j, n, r)];
        if (d == 1) continue;
        d = std::gcd(d, j);
        if (d != 1) continue;
        ++good;
        // Once 4/5 of the cosets have gcd 1, test the two densities.
        if (5*good < 4*k) continue;
        int64_t bound = 1 + int64_t(n)*(k-good);
        int64_t gap = int64_t(r) - 4*bound;
        if (gap > 0 && Wide(n)*n*gap*gap > Wide(16)*r*r*r) return 1;
    }
    // If every coset has gcd 1 the trace word is constant on units.
    return good == k ? 2 : 0;
}

int main() {
    std::vector<bool> prime(limit+1, true);
    std::vector<int> degrees;
    for (int i = 2; i <= limit; ++i) {
        if (!prime[i]) continue;
        if (i >= 3) degrees.push_back(i);
        for (int j = i+i; j <= limit; j += i) prime[j] = false;
    }
    long long checked = 0, hits = 0, mixing = 0, full = 0;
    std::vector<std::pair<int,uint64_t>> left;
#pragma omp parallel for schedule(dynamic, 4) reduction(+:checked,hits,mixing,full)
    for (int i = 0; i < int(degrees.size()); ++i) {
        int n = degrees[i];
        Wide n5 = Wide(n)*n*n*n*n;
        for (int k = 2; ; k += 2) {
            assert(k <= 10000);
            uint64_t r = uint64_t(k)*n+1;
            if (Wide(r)*r*r > n5) break;
            ++checked;
            if (power(2, n, r) != 1) continue;
            ++hits;
            int result = reject(n, k, r);
            if (result == 1) ++mixing;
            else if (result == 2) ++full;
            else {
#pragma omp critical
                left.emplace_back(n, r);
            }
        }
    }
    std::sort(left.begin(), left.end());
    std::cout << degrees.size() << " degrees, " << checked << " tests, " << hits
              << " orders, " << mixing << " by mixing, " << full << " by full coverage\n";
    for (auto [n, r] : left) std::cout << n << ' ' << r << '\n';
}
