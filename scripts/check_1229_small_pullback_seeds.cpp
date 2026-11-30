// NTL and C++17. Invoke through check_1229_small_pullback_seeds.py.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
constexpr int Q = 1024;
constexpr int n = 1229;
constexpr int flags = 33;
using Word = std::uint64_t;
using Fibre = std::array<Word, 16>;

GF2X binary(const ZZ& value) {
    std::vector<unsigned char> bytes(NumBytes(value));
    BytesFromZZ(bytes.data(), value, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

class TraceSieve {
    std::vector<int> product = std::vector<int>(Q * Q);
    std::array<int, Q> inverse{}, trace{};
    std::array<int, flags> poles{}, multipliers{}, shifts{};
    // For each numerator and low six bits of the denominator shift,
    // this is the set of all constants giving absolute trace one.
    std::vector<Fibre> masks = std::vector<Fibre>(Q * 64);
    int mul(int a, int b) const { return product[a * Q + b]; }

public:
    TraceSieve() {
        std::array<int, Q-1> power{};
        std::array<int, Q> logarithm{};
        int z = 1;
        for (int i = 0; i < Q-1; ++i) {
            power[i] = z;
            logarithm[z] = i;
            z <<= 1;
            if (z & Q) z ^= 0x409;
            if (z == 1 && i != Q-2) throw std::runtime_error("constant generator");
        }
        for (int a = 1; a < Q; ++a) {
            inverse[a] = power[(Q-1-logarithm[a]) % (Q-1)];
            for (int b = 1; b < Q; ++b)
                product[a*Q+b] = power[(logarithm[a]+logarithm[b]) % (Q-1)];
        }
        for (int a = 0; a < Q; ++a) {
            int v = a;
            for (int j = 0; j < 10; ++j) {
                trace[a] ^= v;
                v = mul(v, v);
            }
        }
        for (int top = 1; top < Q; ++top)
            for (int denominator = 1; denominator < Q; ++denominator)
                if (trace[mul(top, inverse[denominator])])
                    for (int low = 0; low < 64; ++low)
                        masks[top*64+low][denominator>>6] |=
                            Word(1) << ((denominator&63)^low);
        int b = 0, c = 6, e = 285;
        for (int i = 0; i < flags; ++i) {
            poles[i] = b;
            multipliers[i] = c;
            shifts[i] = trace[e];
            int h = mul(b,b)^b^285;
            if (!h) throw std::runtime_error("pole on finite orbit");
            e = mul(c, inverse[h]);
            b = mul(6, inverse[h]);
            c = mul(b, e);
        }
        if (b != poles[6] || c != multipliers[6] || trace[e] != shifts[6])
            throw std::runtime_error("incorrect period");
    }

    // Check all constants in P(T)+A*T+C. The input polynomial P is monic
    // with zero constant. A is zero for degree one, otherwise unrestricted.
    unsigned slice(const std::vector<int>& p, bool vary_linear) const {
        const int degree = static_cast<int>(p.size())-1;
        std::array<int, flags> value{}, derivative{};
        for (int i = 0; i < flags; ++i) {
            int a = 0, b = 0;
            for (auto it = p.rbegin(); it != p.rend(); ++it) {
                b = mul(b,poles[i])^a;
                a = mul(a,poles[i])^*it;
            }
            value[i] = a;
            derivative[i] = mul(b,multipliers[i]);
        }
        unsigned count = 0;
        for (int linear = 0; linear < (vary_linear ? Q : 1); ++linear) {
            Fibre possible;
            possible.fill(~Word(0));
            for (int i = 0; i < flags; ++i) {
                int v = value[i]^mul(linear,poles[i]);
                int d = derivative[i]^mul(linear,multipliers[i]);
                const auto& allowed = masks[d*64+(v&63)];
                bool want_zero = (degree&1) && shifts[i];
                Word any = 0;
                for (int high = 0; high < 16; ++high) {
                    Word mask = allowed[high^(v>>6)];
                    if (want_zero) {
                        mask = ~mask;
                        if (high == (v>>6)) mask &= ~(Word(1) << (v&63));
                    }
                    possible[high] &= mask;
                    any |= possible[high];
                }
                if (!any) break;
            }
            for (Word w : possible) count += __builtin_popcountll(w);
        }
        return count;
    }

    void exhaust() const {
        if (slice({0,1},false) || slice({0,0,1},true))
            throw std::runtime_error("degree one or two survivor");
        for (int a = 0; a < Q; ++a)
            if (slice({0,0,a,1},true)) throw std::runtime_error("degree three survivor");
        // A known reducible quartic satisfies all flags and tests the
        // constant sieving path independently of the irreducible seeds.
        if (!slice({0,191,442,659,1},false))
            throw std::runtime_error("positive control lost");
        std::cout << "No monic polynomials survive in degrees 1, 2, 3.\n";
    }
};

GF2X seed_norm(const GF2XModulus& f, const GF2X& theta,
             const std::vector<int>& coefficients) {
    GF2X value, x(1,1);
    for (auto it=coefficients.rbegin(); it!=coefficients.rend(); ++it) {
        GF2X constant;
        for (int b = 9; b >= 0; --b) {
            constant = MulMod(constant,theta,f);
            if ((*it >> b) & 1) constant += 1;
        }
        value = MulMod(value,x,f)+constant;
    }
    const ZZ g = power2_ZZ(n)-1;
    const ZZ norm_exponent = (power2_ZZ(10*n)-1)/g;
    return PowerMod(value,norm_exponent,f);
}

void check_phases(const GF2XModulus& f, const GF2X& anchor, const GF2X& norm,
                  int degree, const std::string& name) {
    const ZZ g = power2_ZZ(n)-1;
    for (std::string s : {"36871","46703","10543179280661916121033",
                          "9536289355314392579996071515160583098298616686033085857"}) {
        ZZ p = to_ZZ(s.c_str());
        if (g%p != 0) throw std::runtime_error("incorrect prime divisor");
        GF2X target = PowerMod(norm,g/p,f);
        GF2X step = PowerMod(anchor,(g/p)*degree,f);
        GF2X power(1);
        std::cout << name << " " << p << " failures";
        for (int i=0; i<n; ++i) {
            if (power==target) std::cout << " " << i;
            power=MulMod(power,step,f);
            for (int j=0;j<11;++j) step=SqrMod(step,f);
        }
        if (!IsOne(power)) throw std::runtime_error("period failed");
        std::cout << "\n";
    }
}
}

int main() {
    TraceSieve().exhaust();
    NTL::ZZ modulus, constant;
    if (!(std::cin>>modulus>>constant)) return 1;
    auto polynomial = binary(modulus), theta = binary(constant);
    if (deg(polynomial)!=10*n) throw std::runtime_error("binary modulus degree");
    NTL::GF2XModulus f(polynomial);
    auto x=NTL::GF2X(1,1);
    auto z=NTL::PowerMod(x,(NTL::power2_ZZ(10*n)-1)/(NTL::power2_ZZ(n)-1),f);
    for (const std::string name : {"seroussi", "generator"}) {
        NTL::ZZ mask;
        if (!(std::cin >> mask)) return 1;
        const auto value = binary(mask);
        if (deg(value) >= deg(polynomial) ||
            NTL::PowerMod(value,NTL::power2_ZZ(n),f) != value)
            throw std::runtime_error("invalid subfield value");
        check_phases(f,z,NTL::PowerMod(value,NTL::to_ZZ(10),f),1264,name);
    }
    int d;
    while (std::cin>>d) {
        std::vector<int> p(d+1);
        for (int& c:p) if (!(std::cin>>c) || c<0 || c>=Q) return 1;
        if (p.back()!=1) throw std::runtime_error("seed not monic");
        check_phases(f,z,seed_norm(f,theta,p),d,std::to_string(d));
    }
}
