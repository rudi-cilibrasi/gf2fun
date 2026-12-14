// Search normalized irreducible binary trinomials and pentanomials of order <= n^2.
// Run check_quadratic_trace_sieve.py to build this and factor the survivors.
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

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
    std::vector<uint16_t> label(r, UINT16_MAX);
    for (int a = 0; a < r; ++a) {
        if (label[a] != UINT16_MAX) continue;
        if (reps.size() >= UINT16_MAX) std::abort();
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
            // Group nearby representatives to reuse cache lines from the orbit table.
            std::sort(shifts.begin(), shifts.end());
            uint32_t active = 0;
            for (int i = 0; i < int(reps.size()); ) {
                int batch = 1;
                while (batch < 32 && i+batch < int(reps.size()) &&
                       reps[i+batch]-reps[i] < 256) ++batch;
                uint32_t accum[32] = {};
                for (int shift : shifts) {
                    int start = reps[i]-shift;
                    if (start >= 0 || reps[i+batch-1] < shift) {
                        int add = (start < 0 ? r : 0)-shift;
                        for (int t = 0; t < batch; ++t)
                            accum[t] ^= current[label[reps[i+t]+add]];
                    } else {
                        for (int t = 0; t < batch; ++t) {
                            int y = reps[i+t]-shift;
                            accum[t] ^= current[label[y<0 ? y+r : y]];
                        }
                    }
                }
                for (int t = 0; t < batch; ++t) {
                    next[i+t] = accum[t] ^ (current[i+t] & zeros);
                    active |= next[i+t];
                }
                i += batch;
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
    int lower = 2, upper = 2000;
    bool list = false;
    if (argc == 4 && (std::string(argv[1]) == "--range" || std::string(argv[1]) == "--list")) {
        list = std::string(argv[1]) == "--list";
        lower = std::stoi(argv[2]);
        upper = std::stoi(argv[3]);
        if (lower < 2 || upper < lower || upper > 3000) return 2;
    } else if (argc != 1) return 2;

    const int limit = upper*upper;
    std::vector<int> first(limit+1), orders(limit+1);
    for (int p = 2; p <= limit; ++p)
        if (!first[p])
            for (int j = p; j <= limit; j += p)
                if (!first[j]) first[j] = p;

    int range = 0, normalized = 0;
    std::vector<int> candidates;
    orders[1] = 1;
    for (int r = 3; r <= limit; r += 2) {
        int p = first[r], m = r/p;
        int& n = orders[r];
        if (p == r) {
            n = p-1;
            for (int a = p-1; a > 1; a /= first[a]) {
                int l = first[a];
                if (n%l == 0 && pow2(n/l, p) == 1) n /= l;
            }
        } else if (m%p == 0) {
            // The reduction kernel has order p, so the order stays or grows by p.
            n = orders[m];
            if (pow2(n, r) != 1) n *= p;
        } else {
            n = std::lcm(orders[m], orders[p]);
        }
        if (n < lower || n > upper || n*n < r) continue;
        ++range;
        bool dilation = false;
        for (int a = r; a > 1; a /= first[a])
            if (orders[r/first[a]] * first[a] == n) dilation = true;
        if (dilation) continue;
        ++normalized;
        // A normalized single orbit requires a prime modulus.
        if (p == r && n == r-1 && r > 5) continue;
        candidates.push_back(r);
    }
    std::cerr << range << " in range, " << normalized << " normalized, "
              << candidates.size() << " after single-orbit test\n";
    if (list) {
        for (int r : candidates) std::cout << r << ' ' << orders[r] << '\n';
        return 0;
    }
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
