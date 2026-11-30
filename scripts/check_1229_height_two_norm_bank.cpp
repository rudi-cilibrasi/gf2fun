// Check coefficient-field norms and primary orders in the (6,246) model.
// Input: E, H, scalar embedding, g, W0 in H, component, four known primes,
// row count, then (packed F1024 polynomial, g-coordinate, component exponent).
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

static ZZ integer() {
    ZZ v;
    if (!(std::cin >> v) || v < 0) throw std::invalid_argument("invalid integer");
    return v;
}

static GF2X polynomial(const ZZ& v) {
    std::vector<unsigned char> bytes(std::max(1L, NumBytes(v)));
    BytesFromZZ(bytes.data(), v, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

int main() {
    try {
        const GF2XModulus E(polynomial(integer())), H(polynomial(integer()));
        const GF2X theta = polynomial(integer()), g = polynomial(integer());
        const GF2X w0 = polynomial(integer());
        const ZZ order = power2_ZZ(1229)-1, component = integer();
        if (deg(E)!=12290 || deg(H)!=1229 || component<=1 || order%component!=0
            || !IsZero(CompMod(H.val(),g,E)))
            throw std::invalid_argument("incorrect fields or component");
        const GF2X projected = PowerMod(w0,order/component,H);
        std::array<ZZ,4> primes;
        for (auto& p : primes) {
            p = integer();
            if (p<=1 || order%p!=0) throw std::invalid_argument("invalid prime factor");
        }
        const long count = conv<long>(integer());
        std::array<GF2X,10> x;
        SetCoeff(x[0],1);
        for (int i=1;i<10;++i) {
            x[i]=x[i-1];
            for (int j=0;j<1229;++j) SqrMod(x[i],x[i],E);
        }
        std::array<std::array<GF2X,1024>,10> constants;
        for (int i=0;i<10;++i) {
            GF2X twist=theta, power(1);
            for (int j=0;j<(1229*i)%10;++j) SqrMod(twist,twist,E);
            for (int j=0;j<10;++j) {
                for (int k=0;k<(1<<j);++k) constants[i][k+(1<<j)]=constants[i][k]+power;
                power=MulMod(power,twist,E);
            }
        }
        long units=0;
        for (long row=0;row<count;++row) {
            const ZZ packed=integer();
            const GF2X coord=polynomial(integer());
            const ZZ e=integer();
            if (IsZero(packed) || deg(coord)>=deg(H) || e>=component)
                throw std::invalid_argument("noncanonical norm row");
            GF2X norm(1);
            for (int i=0;i<10;++i) {
                GF2X v;
                for (long j=(NumBits(packed)-1)/10;j>=0;--j) {
                    const long c=conv<long>((packed>>(j*10))%1024);
                    v=MulMod(v,x[i],E)+constants[i][c];
                }
                norm=MulMod(norm,v,E);
            }
            if (CompMod(coord,g,E)!=norm || PowerMod(coord,order/component,H)!=PowerMod(projected,e,H))
                throw std::runtime_error("incorrect norm coordinate or logarithm");
            for (const ZZ& p : primes)
                if (IsOne(PowerMod(coord,order/p,H))) throw std::runtime_error("missing known primary component");
            if (IsOne(GCD(e,component))) ++units;
        }
        if (std::cin>>std::ws && !std::cin.eof()) throw std::invalid_argument("extra input");
        std::cout<<"Verified "<<count<<" original norms, projected logarithms and four primary powers; "
                 <<units<<" unit exponents.\n";
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}
