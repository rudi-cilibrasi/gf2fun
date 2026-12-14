// Input lines give degree n, factor count, and prime factors with multiplicities.
// Output all irreducible trinomials and (n >= 5) irreducible pentanomials
// through the first primitive pentanomial layer, with exact index.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <vector>
#include <stdexcept>

using namespace NTL;

ZZ index_of_x(const GF2X& f, const std::vector<ZZ>& primes) {
    GF2XModulus modulus(f);
    ZZ size = power2_ZZ(deg(f))-1, order = size;
    // Before testing occurrence j of p, at most j-1 copies were removed.
    for (const ZZ& p : primes) {
        if (IsOne(PowerXMod(order/p, modulus))) order /= p;
    }
    return size/order;
}

void census(long n) {
    long count;
    if (n < 2 || !(std::cin >> count) || count < 1 || count > n)
        throw std::runtime_error("bad degree or factor count");
    std::vector<ZZ> primes(count);
    ZZ product(1);
    for (auto& p : primes) {
        if (!(std::cin >> p) || p < 2) throw std::runtime_error("bad factor");
        product *= p;
    }
    if (product != power2_ZZ(n)-1) throw std::runtime_error("bad product");
    bool found = false;
    for (long k=1; k<=n/2; ++k) {
        GF2X f;
        for (long e : {0L,k,n}) SetCoeff(f,e);
        if (!IterIrredTest(f)) continue;
        ZZ index = index_of_x(f,primes);
        std::cout << n << ',' << k << ",0,0," << index << '\n';
        if (IsOne(index)) found = true;
    }
    if (n >= 5) found = false;
    // Finish the entire first successful layer, including ties.
    for (long c=3; c<n && !found; ++c)
        for (long b=2; b<c; ++b)
            for (long a=1; a<b; ++a) {
                GF2X f;
                for (long e : {0L,a,b,c,n}) SetCoeff(f,e);
                if (!IterIrredTest(f)) continue;
                ZZ index = index_of_x(f,primes);
                std::cout << n << ',' << a << ',' << b << ',' << c << ',' << index << '\n';
                if (IsOne(index)) found = true;
            }
    if (!found) throw std::runtime_error("no witness");
}
int main() {
    long n;
    while (std::cin >> n) census(n);
    return std::cin.eof() ? 0 : 1;
}
