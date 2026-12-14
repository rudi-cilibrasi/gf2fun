// Direct check of the two-prime tap criterion for the small 3,7 cases.
// Compile with C++17, NTL and optionally OpenMP.
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <utility>

using namespace NTL;

int main() {
    for (auto [s,t] : {std::pair{3,7}, {9,7}, {3,49}, {27,7}, {9,49}, {81,7}}) {
        int n = s*t;
        ZZ all = power2_ZZ(n)-1;
        ZZ separate = (power2_ZZ(s)-1)*(power2_ZZ(t)-1);
        ZZ mixed = all;
        while (GCD(mixed,separate)>1) mixed /= GCD(mixed,separate);
        ZZ exponent = all/mixed;
        long tested=0, missing=0, wrong=0;
        #pragma omp parallel for reduction(+:tested,missing,wrong) schedule(dynamic)
        for (int i=1; i<n; ++i) {
            // Repeating i three times encodes one tap. Keep one reciprocal.
            for (int j=i; j<n-i; ++j) {
                for (int k=(j==i ? i : j+1); k<=(j==i ? i : n-i); ++k) {
                    if (k+i>n || (k+i==n && 2*j>n)) continue;
                    GF2X f;
                    for (int x : {0,i,j,k,n}) SetCoeff(f,x);
                    if (!IterIrredTest(f)) continue;
                    ++tested;
                    bool absent = IsOne(PowerXMod(exponent,GF2XModulus(f)));
                    missing += absent;
                    wrong += (absent != (i%t==0 && j%t==0 && k%t==0));
                }
            }
        }
        std::cout << n << ' ' << tested << ' ' << missing << ' ' << wrong << std::endl;
        if (wrong) return 1;
    }
}
