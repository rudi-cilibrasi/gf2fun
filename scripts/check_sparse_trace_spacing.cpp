// Enumerate possible normalized pentanomial orders R <= n^(7/5).
// Build with g++ -O3 -std=c++17 -fopenmp, then run without arguments.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Wide = unsigned __int128;
constexpr int limit = 1000000;

Wide power(int a, int k) {
    Wide value = 1;
    while (k--) value *= a;
    return value;
}

int pow2(int exponent, int modulus) {
    long long base = 2, value = 1;
    while (exponent) {
        if (exponent & 1) value = value * base % modulus;
        base = base * base % modulus;
        exponent >>= 1;
    }
    return value;
}

bool trace_possible(int r, int n, std::vector<int>& marked) {
    const int bound = (n - 1) / 2;
    // Each orbit has an odd representative (divide even residues by two).
    for (int a = 1; a < r; a += 2) {
        if (marked[a] == r || std::gcd(a, r) != 1) continue;
        int h = 0, x = a;
        do {
            marked[x] = r;
            if (h != 1 && x <= bound && (x & 1)) h = std::gcd(h, x);
            x += x;
            if (x >= r) x -= r;
        } while (x != a);
        if (h != 1) return true;
    }
    return false;
}

int main() {
    std::vector<int> phi(limit + 1), orders(limit + 1, 1);
    std::vector<std::vector<int>> primes(limit + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (int p = 2; p <= limit; ++p) {
        if (phi[p] != p) continue;
        for (int j = p; j <= limit; j += p) {
            phi[j] -= phi[j] / p;
            primes[j].push_back(p);
        }
    }
    int range = 0, normalized = 0;
    std::vector<int> packed;
    for (int r = 3; r <= limit; r += 2) {
        int& n = orders[r];
        n = phi[r];
        for (int p : primes[phi[r]])
            while (n % p == 0 && pow2(n / p, r) == 1) n /= p;
        // Above the cap the inequality holds automatically, since R^5 <= 10^30.
        if (power(std::min(n, 100000), 7) < power(r, 5)) continue;
        ++range;
        bool dilation = false;
        for (int p : primes[r]) dilation |= orders[r / p] * p == n;
        if (dilation) continue;
        ++normalized;
        if (5 * power(n, 4) <= 16 * power(r, 3)) packed.push_back(r);
    }
    std::cerr << range << " in range, " << normalized << " normalized, "
              << packed.size() << " after packing\n";
    std::vector<std::pair<int,int>> possible;
#pragma omp parallel
    {
        std::vector<int> marked(limit + 1);
#pragma omp for schedule(dynamic, 4)
        for (int i = 0; i < int(packed.size()); ++i) {
            int r = packed[i], n = orders[r];
            if (n == phi[r] ? r == 5 : trace_possible(r, n, marked)) {
#pragma omp critical
                possible.emplace_back(r, n);
            }
        }
    }
    std::sort(possible.begin(), possible.end());
    for (auto [r, n] : possible) std::cout << r << ' ' << n << '\n';
}
