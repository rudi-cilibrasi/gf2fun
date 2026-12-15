// Find all degree-1229 places on the supplied binary Frobenius graphs.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace NTL;
struct Row { int q, a, b; };
GF2X poly(int m, int step) {
    GF2X p;
    for (int j=0; m; ++j, m>>=1) if (m&1) SetCoeff(p, j*step);
    return p;
}
ZZ mask(const GF2X& f) {
    ZZ m;
    for (int i=0; i<=deg(f); ++i) if (IsOne(coeff(f,i))) SetBit(m,i);
    return m;
}
int main() {
    std::vector<Row> rows;
    Row r;
    while (std::cin >> r.q >> r.a >> r.b) rows.push_back(r);
    #pragma omp parallel for schedule(dynamic,4)
    for (size_t i=0; i<rows.size(); ++i) {
        auto [q,a,b]=rows[i];
        int step=q<0 ? -q:1;
        GF2X f=poly(a,step)+(poly(b,step) << (q<0 ? 1:q));
        if (deg(f)<1229) continue;
        GF2XModulus mod(f);
        GF2X x=poly(2,1), h=x;
        for (int j=0; j<1229; ++j) SqrMod(h,h,mod);
        h=GCD(f,h+x);
        h/=GCD(h,x*x+x);
        if (deg(h)%1229) throw std::logic_error("degree");
        if (deg(h)==0) continue;
        vec_GF2X factors;
        if (deg(h)==1229) append(factors,h);
        else EDF(factors,h,1229);
        for (const auto& g:factors) {
            #pragma omp critical
            std::cout << q << ' ' << a << ' ' << b << ' ' << mask(g) << std::endl;
        }
    }
}
