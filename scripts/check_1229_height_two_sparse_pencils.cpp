// Optional census and order tests for check_1229_height_two_sparse_pencils.py.
// Build with g++ -O3 -std=c++17 SOURCE -lntl -lgmp -o BACKEND.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>

#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
using namespace std;

static GF2X binary(const ZZ& x) {
    vector<unsigned char> bytes(max(1L, NumBytes(x)));
    BytesFromZZ(bytes.data(), x, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

static GF2EX unpack(ZZ x, int width) {
    const ZZ mask = power2_ZZ(width)-1;
    GF2EX result;
    for (int i=0; !IsZero(x); ++i, x >>= width)
        SetCoeff(result, i, to_GF2E(binary(x & mask)));
    return result;
}

using Planes = array<GF2X, 10>;

static Planes multiply(const Planes& left, const Planes& right) {
    array<GF2X, 19> product;
    for (int i=0; i<10; ++i)
        for (int j=0; j<10; ++j)
            product[i+j] += left[i]*right[j];
    for (int i=18; i>=10; --i) {
        product[i-10] += product[i];
        product[i-7] += product[i];
    }
    Planes result;
    for (int i=0; i<10; ++i) result[i] = product[i];
    return result;
}

static Planes twist(const Planes& a, int shift) {
    Planes result;
    for (int i=0; i<10; ++i) {
        auto c = to_GF2E(GF2X(i,1));
        for (int k=0; k<shift; ++k) sqr(c,c);
        for (int j=0; j<10; ++j)
            if (IsOne(coeff(rep(c),j))) result[j] += a[i];
    }
    return result;
}

static GF2X coefficient_norm(const GF2EX& polynomial) {
    Planes input;
    for (long k=0; k<=deg(polynomial); ++k)
        for (int i=0; i<10; ++i)
            if (IsOne(coeff(rep(coeff(polynomial,k)),i))) SetCoeff(input[i],k);
    const auto pair = multiply(input, twist(input,5));
    const auto four = multiply(pair, twist(pair,1));
    const auto eight = multiply(four, twist(four,2));
    const auto all = multiply(eight, twist(pair,4));
    for (int i=1; i<10; ++i)
        if (!IsZero(all[i])) throw runtime_error("norm outside the binary subring");
    return all[0];
}

static void census(bool quartic_targets) {
    ZZ modulus_mask, root_mask;
    if (!(cin >> modulus_mask >> root_mask)) throw runtime_error("missing model");
    GF2E::init(binary(to_ZZ(0x409)));
    const auto g = unpack(modulus_mask,10);
    const GF2EXModulus field(g);
    auto root = unpack(root_mask,1) % g;
    const auto initial = root;
    if (quartic_targets) {
        int a,b,c;
        if (!(cin>>a>>b>>c) || deg(g)!=1229 ||
            !IsZero(PowerMod(root,1229,field)+PowerMod(root,c,field)+
                    PowerMod(root,b,field)+PowerMod(root,a,field)+1))
            throw runtime_error("incorrect degree-1229 sparse root");
    }
    // Absolute roots of a relative degree d lie in F_(2^(10d)).
    // Testing 120 also covers the sextics, since 60 divides 120.
    const int first = quartic_targets ? 80 : 30;
    const int last = quartic_targets ? 120 : 40;
    const GF2X x(1,1);
    for (int j=0; j<1229; ++j) {
        auto norm = coefficient_norm(root);
        GF2XModulus divisor(norm);
        GF2X power = x, factors;
        for (int i=1; i<=last; ++i) {
            SqrMod(power,power,divisor);
            if (i==first || i==last) {
                auto shared = GCD(power+x,norm);
                if (i==first) factors=shared;
                else factors*=shared/GCD(shared,factors);
            }
        }
        vec_pair_GF2X_long binary_factors;
        CanZass(binary_factors,factors);
        for (const auto& factor : binary_factors) {
            const long d = deg(factor.a)/gcd(deg(factor.a),10L);
            if (quartic_targets ? (d!=6 && d!=8 && d!=12) : (d!=3 && d!=4)) continue;
            GF2EX lifted;
            conv(lifted,factor.a);
            vec_pair_GF2EX_long relative;
            CanZass(relative,GCD(lifted,root));
            for (const auto& item : relative) {
                if (deg(item.a)!=d) throw runtime_error("incorrect relative degree");
                if (quartic_targets) {
                    ZZ mask;
                    for (int k=d;k>=0;--k) {
                        unsigned char bytes[2];
                        BytesFromGF2X(bytes,rep(coeff(item.a,k)),2);
                        mask=(mask<<10)+bytes[0]+256*bytes[1];
                    }
                    auto quotient=root;
                    long multiplicity=0;
                    while (IsZero(quotient%item.a)) { quotient/=item.a; ++multiplicity; }
                    cout<<j<<' '<<d<<' '<<mask<<' '<<multiplicity<<'\n';
                    continue;
                }
                cout << j;
                for (int k=0;k<=d;++k) {
                    unsigned char bytes[2];
                    BytesFromGF2X(bytes,rep(coeff(item.a,k)),2);
                    cout << " " << (bytes[0]+256*bytes[1]);
                }
                cout << "\n";
            }
        }
        SqrMod(root,root,field);
        if (quartic_targets && j<1228 && root==initial)
            throw runtime_error("short sparse-root orbit");
    }
    if (root!=initial) throw runtime_error("incomplete sparse-root orbit");
}

static void orders() {
    ZZ modulus, scalar_mask, known;
    if (!(cin >> modulus >> scalar_mask >> known)) throw runtime_error("missing order inputs");
    GF2XModulus field(binary(modulus));
    const auto omega=binary(scalar_mask);
    GF2X value, power(1);
    const GF2X x(1,1);
    int mask;
    while (cin >> mask) {
        GF2X c;
        for (int i=9; i>=0; --i) {
            c=MulMod(c,omega,field);
            if ((mask>>i)&1) c+=1;
        }
        value+=MulMod(c,power,field);
        power=MulMod(power,x,field);
    }
    const ZZ group=power2_ZZ(1229)-1;
    const auto norm=PowerMod(value,(power2_ZZ(12290)-1)/group,field);
    const auto projection=PowerMod(norm,group/known,field);
    if (IsOne(PowerMod(norm,known,field))) throw runtime_error("cofactor projection is trivial");
    for (const char* p : {"36871","46703","10543179280661916121033","9536289355314392579996071515160583098298616686033085857"})
        if (IsOne(PowerMod(projection,known/to_ZZ(p),field))) throw runtime_error("missing known prime");
    cout << "verified\n";
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const string mode=argv[1];
    if (mode=="census" || mode=="quartic-targets") census(mode=="quartic-targets");
    else if (mode=="orders") orders();
    else return 2;
}
