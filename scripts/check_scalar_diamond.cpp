// Enumerate the orders in the scalar diamond bound. The prime mode
// outputs two short Frobenius residues for every candidate. The general
// mode rejects orders with an immediate orbit-size contradiction first.
#include <string>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <utility>
#include <vector>

using U = uint64_t;
using S = int64_t;

U power(U a, int p, U m) {
    U y = 1;
    while (p) {
        if (p&1) y = __uint128_t(y)*a % m;
        p >>= 1;
        if (p) a = __uint128_t(a)*a % m;
    }
    return y;
}

bool report(int p, U m, int cost) {
    // The shortest nontrivial odd representatives have cost t or 2|t|.
    using Pair = std::pair<U,S>;
    Pair first{3*m,0}, second = first;
    U r = 1;
    for (int j = 0; j < p; ++j) {
        // The even representative halves to one at the preceding step.
        S t = r&1 ? S(r) : S(r)-S(m);
        if (t != 1) {
            Pair cur{U(t>0 ? t : -2*t), t};
            if (cur.first < U(cost)) return false;
            if (cur < first) {
                second = first;
                first = cur;
            } else if (cur < second) second = cur;
        }
        r *= 2;
        if (r >= m) r -= m;
    }
    assert(r == 1 && first.second && second.second);
    std::printf("%d %llu %lld %lld\n",p,(unsigned long long)m,
                (long long)first.second,(long long)second.second);
    return true;
}

int general(int limit) {
    if (limit < 13 || limit > 10000) return 2;
    int top = 2*limit*limit-1;
    std::vector<int> first(top+1), ord(top+1);
    for (int p = 2; p <= top; ++p) {
        if (!first[p]) {
            first[p] = p;
            if (p <= top/p)
                for (int a = p*p; a <= top; a += p)
                    if (!first[a]) first[a] = p;
        }
    }
    ord[1] = 1;
    int count = 0, passed = 0;
    for (int m = 3; m <= top; m += 2) {
        int p = first[m], q = m/p;
        int& n = ord[m];
        if (p == m) {
            n = p-1;
            for (int t = n; t > 1; t /= first[t]) {
                int d = first[t];
                if (n%d == 0 && power(2,n/d,p) == 1) n /= d;
            }
        } else if (q%p) n = std::lcm(ord[p],ord[q]);
        else {
            n = ord[q];
            if (power(2,n,m) != 1) n *= p;
        }
        if (n < 13 || n > limit || 3*n*n > 4*m || m >= 2*n*n) continue;
        ++count;
        int cost = n%3 == 0 ? 2*n : (n%2 == 0 ? 3*n : 6*n);
        if (report(n,m,cost)) ++passed;
    }
    std::fprintf(stderr,"%d orders, %d selected\n",count,passed);
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--general")
        return general(std::atoi(argv[2]));
    int limit = argc == 1 ? 1000000 : std::atoi(argv[1]);
    if (limit < 5 || limit > 1000000) return 2;
    std::vector<bool> composite(limit+1);
    std::vector<int> primes;
    for (int p = 3; p <= limit; p += 2) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p <= limit/p)
            for (int k = p*p; k <= limit; k += 2*p) composite[k] = true;
    }
#pragma omp parallel for schedule(dynamic,8)
    for (int index = 0; index < int(primes.size()); ++index) {
        int p = primes[index];
        // ceil((3p^2-4)/(8p)) = ceil(3p/8) for p>=5.
        int lo = p == 3 ? 1 : (3*p+7)/8;
        std::vector<unsigned char> skip(p-lo);
        for (int q : primes) {
            if (q >= p || q > 1024) break;
            int inverse = power(2*p%q,q-2,q);
            int offset = (q-(lo+inverse)%q)%q;
            for (int i = offset; i < p-lo; i += q) skip[i] = 1;
        }
        for (int k = lo; k < p; ++k) {
            if (skip[k-lo]) continue;
            U m = 2*U(p)*k+1;
            if (m%8 != 1 && m%8 != 7) continue;
            if (power(2,p,m) == 1) report(p,m,0);
        }
    }
}
