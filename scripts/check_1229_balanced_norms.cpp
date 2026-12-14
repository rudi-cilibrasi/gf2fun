// Build a binary model for H F_(2^e) using z = r + u, e odd, Tr(u) = 0.
// Compile with c++ -O3 -std=c++17 ... -lntl -lgmp
#include <NTL/GF2EX.h>
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <stdexcept>
using namespace NTL;
using namespace std;

static void require(bool ok) {
    if (!ok) throw runtime_error("invalid compositum or failed order test");
}

// A prime with ord_p(2) = n odd is 1 or 7 modulo 8.
static void sieve(long n, const ZZ& residual) {
    for (long j = 1; j <= (1L << 26); ++j) {
        long p = 1 + 2*n*j;
        if (p % 8 != 1 && p % 8 != 7) continue;
        if (p%3 == 0 || p%5 == 0 || p%7 == 0 || p%11 == 0 || p%13 == 0) continue;
        if (PowerMod(2,n,p) == 1) require(residual % p != 0);
    }
}

int main() {
    constexpr long m = 1229;
    long e, a, b, c, width;
    unsigned long bits;
    require(bool(cin >> e >> a >> b >> c >> bits >> width));
    require(e > 1 && e < 63 && e % 2);
    GF2X g;
    for (long i = 0; i <= e; ++i) if ((bits >> i) & 1) SetCoeff(g, i);
    require(deg(g) == e && IsZero(coeff(g,e-1)) && IterIrredTest(g));
    GF2E::init(g);
    GF2EX product;
    set(product);
    GF2E u = to_GF2E(GF2X(1,1));
    for (long i = 0; i < e; ++i) {
        GF2EX linear, term;
        SetX(linear);
        linear += u;
        set(term);
        for (long j : {a,b,c,m}) term += power(linear,j);
        product *= term;
        u = sqr(u);
    }
    GF2X poly;
    for (long j = 0; j <= m*e; ++j) {
        require(deg(rep(coeff(product,j))) <= 0);
        if (!IsZero(coeff(product,j))) SetCoeff(poly,j);
    }
    require(deg(poly) == m*e);
    GF2XModulus mod(poly);
    GF2X z(1,1), r, conjugate = z;
    for (long j = 0; j < e; ++j) {
        r += conjugate;
        for (long k = 0; k < m; ++k) SqrMod(conjugate,conjugate,mod);
    }
    GF2X w = z+r, check, value;
    for (long j : {0L,a,b,c,m}) check += PowerMod(r,j,mod);
    require(IsZero(check));
    for (long j = 0; j <= e; ++j) if (IsOne(coeff(g,j))) check += PowerMod(w,j,mod);
    require(IsZero(check));
    GF2X power_w;
    set(power_w);
    for (long i = 0; i < e; ++i) {
        GF2X coefficient;
        for (long j = 0; j <= width; ++j) {
            int bit;
            require(bool(cin >> bit));
            if (bit) SetCoeff(coefficient,j);
        }
        GF2X at_r;
        CompMod(at_r,coefficient,r,mod);
        value += MulMod(at_r,power_w,mod);
        MulMod(power_w,power_w,w,mod);
    }
    ZZ order = power2_ZZ(m*e)-1, known, p;
    require(bool(cin >> known) && order % known == 0);
    GF2X part = PowerMod(value,order/known,mod);
    require(IsOne(PowerMod(part,known,mod)));
    ZZ residual;
    require(bool(cin >> residual) && order % residual == 0);
    while (cin >> p) {
        require(known % p == 0 && !IsOne(PowerMod(part,known/p,mod)));
        cout << p << endl;
    }
    require(!IsOne(PowerMod(value,order/residual,mod)));
    sieve(m*e,residual);
    cout << "residual" << endl;
}
