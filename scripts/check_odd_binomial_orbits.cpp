// Enumerate all small outer factors of the odd binomial family for even d.
// C++17 with NTL and GMP. OpenMP is optional. Output order is immaterial.
// Each record contains degree, residue of d, and decimal coefficient mask.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace NTL;
using namespace std;
using Indices = pair<long, long>;

ZZ integer(const GF2X &p) {
    vector<unsigned char> b(NumBytes(p));
    BytesFromGF2X(b.data(), p, b.size());
    return ZZFromBytes(b.data(), b.size());
}

// Iterate R(X)=X^2+1/X, then equate its a-th iterate with the
// t-th Frobenius. For negative t apply the inverse shift to both sides.
GF2X equation(long a, long t) {
    GF2X x(1, 1), p = x, q(0, 1);
    for (long i = 0; i < a; i++) {
        GF2X r = p * sqr(p) + q * sqr(q);
        q = p * sqr(q);
        p = r;
    }
    if (t >= 0)
        return p + (q << (1L << t));
    for (; t < 0; t++) {
        p = sqr(p);
        q = sqr(q);
    }
    return p + (q << 1);
}
int main(int argc, char **argv) {
    long bound = argc > 1 ? stol(argv[1]) : 200;
    if (bound < 1 || bound > 200)
        return 2;
    // Group residues that can use one small auxiliary polynomial.
    map<Indices, vector<Indices>> groups;
    for (long j = 1; j <= bound; j++)
        for (long r = 0; r < j; r += gcd(j, 2L)) {
            long best = 1L << 30;
            Indices choice;
            for (long a = 1, degree = 3; a <= 13; a++, degree *= 3) {
                for (long t = -20; t <= 20; t++)
                    if ((a * r - t) % j == 0) {
                        long long cost =
                            t >= 0 ? degree + (1L << t) : (static_cast<long long>(degree) << (-t)) + 1;
                        if (cost < best) {
                            best = cost;
                            choice = {a, t};
                        }
                    }
            }
            if (!choice.first)
                return 3;
            groups[choice].emplace_back(j, r);
        }
    vector<pair<Indices, vector<Indices>>> work(groups.begin(), groups.end());
#pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < work.size(); i++) {
        auto [a, t] = work[i].first;
        GF2X p = equation(a, t);
        if (IsOne(p))
            continue;
        if (IsZero(p))
            abort();
        GF2XModulus m(p);
        GF2X x(1, 1);
        vector<GF2X> powers(1, x);
        for (auto [j, r] : work[i].second) {
            while (long(powers.size()) <= j)
                powers.push_back(SqrMod(powers.back(), m));
            // The first gcd removes repetitions. The second restores the exact
            // Frobenius condition before extracting factors of degree j.
            GF2X f = GCD(p, powers[j] + x);
            if (deg(f) < j)
                continue;
            f = GCD(f, (powers[r] << 1) + x * x * x + 1);
            if (deg(f) < j)
                continue;
            for (auto part : CanZass(f))
                if (deg(part.a) == j) {
#pragma omp critical
                    cout << j << " " << r << " " << integer(part.a) << endl;
                }
        }
    }
}
