// Factor Frobenius pullbacks and the two sparse-root orbits over F_4.
// Build with g++ -O3 -fopenmp -std=c++17 SOURCE -lntl -lgmp -o BACKEND.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

using namespace NTL;
using namespace std;

GF2X binary(long bits) {
    GF2X p;
    for (long i = 0; bits; ++i, bits >>= 1)
        if (bits & 1) SetCoeff(p, i);
    return p;
}

GF2EX quaternary(const ZZ &mask) {
    GF2EX f;
    for (long i = 0; 2*i < NumBits(mask); ++i)
        SetCoeff(f, i, to_GF2E(binary(bit(mask, 2*i) + 2*bit(mask, 2*i+1))));
    return f;
}

long digit(const GF2E &c) {
    return IsOne(coeff(rep(c), 0)) + 2*IsOne(coeff(rep(c), 1));
}

ZZ pack(const GF2EX &f, bool conjugate = false) {
    ZZ out;
    for (long i = deg(f); i >= 0; --i) {
        long c = digit(coeff(f, i));
        if (conjugate && c >= 2) c ^= 1;
        out = 4*out + c;
    }
    return out;
}

void print_factors(const vec_pair_GF2EX_long &factors, bool conjugate) {
    for (const auto &entry: factors)
        cout << " " << pack(entry.a, conjugate) << " " << entry.b;
    cout << "\n";
}

void pullbacks() {
    vector<long> sources;
    long max_degree = 0;
    for (long p; cin >> p;) {
        if (p < 4) throw logic_error("expected a nonconstant quaternary source");
        sources.push_back(p);
        max_degree = max(max_degree, (NumBits(to_ZZ(p))-1)/2);
    }
    #pragma omp parallel
    {
        GF2E::init(binary(7));
        GF2EX h0 = quaternary(to_ZZ(669)), h1 = quaternary(to_ZZ(20));
        vector<vector<GF2EX>> terms(max_degree+1);
        for (int d = 1; d <= max_degree; ++d) {
            terms[d].resize(d+1);
            for (int i = 0; i <= d; ++i)
                terms[d][i] = power(h0, i)*power(h1, d-i);
        }
        #pragma omp for schedule(dynamic, 16)
        for (long j = 0; j < long(sources.size()); ++j) {
            auto p = quaternary(to_ZZ(sources[j]));
            long d = deg(p);
            GF2EX numerator;
            for (long i = 0; i <= d; ++i) numerator += coeff(p, i)*terms[d][i];
            MakeMonic(numerator);
            vec_pair_GF2EX_long factors;
            CanZass(factors, numerator);
            GF2EX product(1);
            for (const auto &entry: factors) product *= power(entry.a, entry.b);
            if (product != numerator) throw logic_error("incomplete pullback factorization");
            #pragma omp critical
            {
                cout << sources[j];
                print_factors(factors, true);
            }
        }
    }
}

// Split the binary coefficient norm; its odd-degree factors stay irreducible
// over F_4 and each even-degree factor splits into two irreducibles of equal degree.
vec_pair_GF2EX_long sparse_factors(GF2EX f) {
    MakeMonic(f);
    GF2X u, v;
    for (long i = 0; i <= deg(f); ++i) {
        long c = digit(coeff(f, i));
        if (c & 1) SetCoeff(u, i);
        if (c & 2) SetCoeff(v, i);
    }
    vec_pair_GF2X_long binary_factors;
    CanZass(binary_factors, sqr(u) + u*v + sqr(v));
    vec_pair_GF2EX_long result;
    for (const auto &entry: binary_factors) {
        GF2EX lift;
        for (long i = 0; i <= deg(entry.a); ++i)
            if (IsOne(coeff(entry.a, i))) SetCoeff(lift, i);
        auto part = GCD(f, lift);
        if (deg(part) <= 0) throw logic_error("missing factor of the coefficient norm");
        vec_pair_GF2EX_long pieces;
        if (deg(entry.a) % 2 == 0 && deg(part) == deg(entry.a))
            CanZass(pieces, part);
        else
            pieces.append(cons(part, 1L));
        for (const auto &piece: pieces) {
            long multiplicity = 0;
            GF2EX quotient;
            while (divide(quotient, f, piece.a)) {
                swap(quotient, f);
                ++multiplicity;
            }
            if (!multiplicity) throw logic_error("missing irreducible factor");
            result.append(cons(piece.a, multiplicity));
        }
    }
    if (!IsOne(f)) throw logic_error("incomplete sparse factorization");
    return result;
}

void conjugates() {
    ZZ modulus, root;
    if (!(cin >> modulus)) throw logic_error("missing relative modulus");
    GF2EXModulus g(quaternary(modulus));
    vector<GF2EX> queries;
    while (cin >> root) {
        GF2EX r;
        for (long i = 0; i < NumBits(root); ++i)
            if (bit(root, i)) SetCoeff(r, i);
        r %= g;
        auto first = r;
        for (long j = 0; j < 1229; ++j) {
            queries.push_back(r);
            r = SqrMod(r, g);
        }
        if (r != first) throw logic_error("root outside the binary subfield");
    }
    if (queries.size() != 2458) throw logic_error("expected two root orbits");
    #pragma omp parallel
    {
        GF2E::init(binary(7));
        #pragma omp for schedule(dynamic, 1)
        for (long j = 0; j < long(queries.size()); ++j) {
            auto factors = sparse_factors(queries[j]);
            #pragma omp critical
            {
                cout << j/1229 << " " << j%1229;
                print_factors(factors, false);
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    GF2E::init(binary(7));
    string mode(argv[1]);
    if (mode == "pullbacks") pullbacks();
    else if (mode == "conjugates") conjugates();
    else return 2;
}
