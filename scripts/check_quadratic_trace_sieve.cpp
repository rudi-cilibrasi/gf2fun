// Search normalized irreducible binary trinomials and pentanomials of order <= n^2.
// Run check_quadratic_trace_sieve.py to build this and factor the survivors.
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

constexpr int max_degree = 2000;
constexpr int limit = max_degree * max_degree;

int pow2(int exponent, int modulus) {
    long long base = 2, value = 1;
    while (exponent) {
        if (exponent & 1) value = value * base % modulus;
        base = base * base % modulus;
        exponent >>= 1;
    }
    return value;
}


// Multiply all trace filters in parallel in F_2[X]/(X^r+1).
// Coefficients are constant on doubling orbits. One bit per prefix.
bool passes_filters(int r, int n) {
    std::vector<int> reps;
    std::vector<int> label(r, -1);
    for (int a = 0; a < r; ++a) {
        if (label[a] != -1) continue;
        int x = a;
        do {
            label[x] = reps.size();
            x += x;
            if (x >= r) x -= r;
        } while (x != a);
        reps.push_back(a);
    }
    int bound = (n-1)/2;
    int count = (bound+1)/2;
    // Primitive-root projector. Nonzero exactly at gcd(a,r)=r/rad(r).
    int q = r, radical = 1;
    for (int p = 3; p*p <= q; p += 2) {
        if (q % p) continue;
        radical *= p;
        while (q % p == 0) q /= p;
    }
    radical *= q;
    // Candidate indices 0,...,count-1 encode odd taps 1,3,... .
    // The final index count encodes the zero prefix.
    for (int offset = 0; offset <= count; offset += 32) {
        uint32_t all = (uint64_t(1) << std::min(count + 1 - offset, 32)) - 1;
        std::vector<uint32_t> current(reps.size()), next(reps.size());
        for (size_t i = 0; i < reps.size(); ++i)
            if (std::gcd(reps[i], r) == r/radical) current[i] = all;
        std::vector<int> shifts(n);
        for (int j = 1; j <= bound; j += 2) {
            uint32_t zeros = all;
            for (int a = 1; a <= j; a += 2)
                if (j%a == 0 && a/2 >= offset && a/2 < offset+32)
                    zeros ^= uint32_t(1) << (a/2-offset);
            int x = j;
            for (int& shift : shifts) {
                shift = x;
                x += x;
                if (x >= r) x -= r;
            }
            uint32_t active = 0;
            for (size_t i = 0; i < reps.size(); ++i) {
                uint32_t word = current[i] & zeros;
                for (int shift : shifts) {
                    int y = reps[i] - shift;
                    word ^= current[label[y < 0 ? y+r : y]];
                }
                next[i] = word;
                active |= word;
            }
            if (!active) {
                // If a later tap in this batch still had a zero prefix,
                // every subsequent batch has failed the same prefix too.
                if (j/2 < offset+31) return false;
                break;
            }
            if (j+2 > bound) return true;
            current.swap(next);
        }
    }
    return bound == 0;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--small") {
        for (int r = 3; r <= 1023; r += 2) {
            int n = 1;
            while (pow2(n, r) != 1) ++n;
            std::cout << r << ' ' << n << ' ' << passes_filters(r, n) << '\n';
        }
        return 0;
    }
    if (argc != 1) return 2;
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
    std::vector<int> candidates;
    for (int r = 3; r <= limit; r += 2) {
        int& n = orders[r];
        n = phi[r];
        for (int p : primes[phi[r]])
            while (n % p == 0 && pow2(n / p, r) == 1) n /= p;
        if (n > max_degree || n*n < r) continue;
        ++range;
        bool dilation = false;
        for (int p : primes[r]) dilation |= orders[r / p] * p == n;
        if (dilation) continue;
        ++normalized;
        if (n != phi[r] || r <= 5) candidates.push_back(r);
    }
    std::cerr << range << " in range, " << normalized << " normalized, "
              << candidates.size() << " after single-orbit test\n";
    std::vector<std::pair<int,int>> possible;
#pragma omp parallel
    {
#pragma omp for schedule(dynamic, 4)
        for (int i = 0; i < int(candidates.size()); ++i) {
            int r = candidates[i], n = orders[r];
            if (passes_filters(r, n)) {
#pragma omp critical
                possible.emplace_back(r, n);
            }
        }
    }
    std::sort(possible.begin(), possible.end());
    for (auto [r, n] : possible) std::cout << r << ' ' << n << '\n';
}
