// Consecutive squares of a cubic unit via its two elementary symmetric functions.
// Build with g++ -O3 -std=c++17 SOURCE -lgmpxx -lgmp.
#include <gmpxx.h>
#include <iostream>

int main() {
    mpz_class m, a, b;
    unsigned long count;
    if (!(std::cin >> m >> a >> b >> count) || m <= 1 || count == 0) return 2;
    const mpz_class first = a+b;
    mpz_class product(1), next_a;
    for (unsigned long i=0; i<count; ++i) {
        next_a = (a*a-2*b)%m;
        b = (b*b-2*a)%m;
        a.swap(next_a);
        product = (product*(a+b-first))%m;
    }
    std::cout << (product+m)%m << '\n';
}
