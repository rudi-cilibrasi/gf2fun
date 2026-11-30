// Independently evaluate monic B-places in the original binary extension,
// form their ten-factor field norms, and verify projected logs and exact indices.
// Build with g++ -O3 -std=c++17 -fopenmp SOURCE -lntl -lgmp -o trace-orders.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

static GF2X binary(const ZZ& mask) {
    std::vector<unsigned char> digits(NumBytes(mask));
    BytesFromZZ(digits.data(),mask,digits.size());
    return GF2XFromBytes(digits.data(),digits.size());
}

int main() {
    ZZ modulus, theta_mask;
    std::array<ZZ,4> primes;
    if (!(std::cin>>modulus>>theta_mask>>primes[0]>>primes[1]>>primes[2]>>primes[3]))
        throw std::runtime_error("missing field parameters");
    const ZZ group=power2_ZZ(1229)-1, primary=primes[0]*primes[1]*primes[2]*primes[3];
    const ZZ cofactor=group/primary;
    GF2XModulus extension(binary(modulus));
    if (deg(extension)!=12290 || group%primary!=0) throw std::runtime_error("invalid field");
    // Use the published period to transfer each norm to GF(2^1229).
    ZZ period_mask, small_field_mask, small_period_mask, embedding_mask;
    if (!(std::cin>>period_mask>>small_field_mask>>small_period_mask>>embedding_mask))
        throw std::runtime_error("missing degree-1229 embedding");
    GF2XModulus small(binary(small_field_mask));
    const GF2X embedding=binary(embedding_mask);
    if (deg(small)!=1229 || CompMod(binary(small_period_mask),embedding,extension)!=binary(period_mask))
        throw std::runtime_error("invalid period embedding");

    // Since the norm is in H, restriction of this column elimination is exact.
    struct Pivot { GF2X source, image; };
    std::vector<Pivot> pivots(deg(extension));
    GF2X left(1),right(1);
    for (int j=0;j<1229;++j) {
        auto a=left,b=right;
        while (!IsZero(a) && !IsZero(pivots[deg(a)].source)) {
            auto &p=pivots[deg(a)];
            a+=p.source; b+=p.image;
        }
        if (IsZero(a)) throw std::runtime_error("dependent field basis");
        pivots[deg(a)]={a,b};
        left=MulMod(left,embedding,extension);
        LeftShift(right,right,1);
    }
    const auto restrict_value=[&](GF2X a) {
        GF2X b;
        while (!IsZero(a)) {
            const auto &p=pivots[deg(a)];
            if (IsZero(p.source)) throw std::runtime_error("norm outside H");
            a+=p.source; b+=p.image;
        }
        return b;
    };
    std::array<GF2X,3> sparse;
    for (int j=1;j<=2;++j) {
        ZZ mask;
        if (!(std::cin>>mask)) throw std::runtime_error("missing sparse coordinate");
        sparse[j]=restrict_value(binary(mask));
    }
    constexpr int width=1024;
    std::array<std::array<GF2X,width>,10> scalars;
    std::array<GF2X,10> roots;
    GF2X x(1,1),theta=binary(theta_mask);
    for (int j=0;j<10;++j) {
        roots[j]=x;
        GF2X v(1);
        for (int h=0;h<10;++h) {
            for (int c=0;c<(1<<h);++c) scalars[j][(1<<h)+c]=scalars[j][c]+v;
            v=MulMod(v,theta,extension);
        }
        if (j<9) {
            for (int h=0;h<1229;++h) SqrMod(x,x,extension);
            for (int h=0;h<9;++h) SqrMod(theta,theta,extension);
        }
    }
    GF2X anchor(1);
    for (const auto &value : roots) anchor=MulMod(anchor,value,extension);
    anchor=restrict_value(SqrMod(anchor,extension));
    struct Row { uint64_t mask; int degree, target; long power; std::array<ZZ,3> digits; };
    std::vector<Row> rows;
    Row row;
    while (std::cin>>row.degree>>row.mask>>row.target>>row.power>>row.digits[0]>>row.digits[1]>>row.digits[2])
        rows.push_back(row);
    const std::array<ZZ,3> moduli{primes[0],primes[1],cofactor};
    std::array<GF2X,3> bases;
    for (int i=0;i<3;++i) bases[i]=PowerMod(anchor,group/moduli[i],small);
    std::vector<int> flags(rows.size());
    bool valid=true;
#pragma omp parallel for schedule(dynamic,8) reduction(&&:valid)
    for (size_t i=0;i<rows.size();++i) {
        const auto &r=rows[i];
        if (r.degree!=3 && r.degree!=6) {valid=false;continue;}
        GF2X norm(1);
        for (int j=0;j<10;++j) {
            GF2X value(1);
            for (int d=r.degree-1;d>=0;--d)
                value=MulMod(value,roots[j],extension)+scalars[j][(r.mask>>(10*d))&1023];
            norm=MulMod(norm,value,extension);
        }
        auto z=restrict_value(norm);
        if (IsZero(z) || (i%127==0 && CompMod(z,embedding,extension)!=norm)) valid=false;
        if (r.target) {
            if (r.target<1 || r.target>2 || r.power<=0) {valid=false;continue;}
            z=MulMod(PowerMod(sparse[r.target],10*r.power,small),InvMod(z,small),small);
        }
        for (int h=0;h<3;++h) {
            if (r.digits[h]<0) continue;
            if (r.digits[h]>=moduli[h] ||
                PowerMod(z,group/moduli[h],small)!=PowerMod(bases[h],r.digits[h],small)) valid=false;
        }
        for (int h=0;h<4;++h)
            if (IsOne(PowerMod(z,group/primes[h],small))) flags[i]|=1<<h;
    }
    if (!valid) throw std::runtime_error("incorrect original-field projected logarithm");
    for (size_t i=0;i<rows.size();++i) std::cout<<rows[i].degree<<" "<<rows[i].mask<<" "<<rows[i].target<<" "<<rows[i].power<<" "<<flags[i]<<"\n";
}
