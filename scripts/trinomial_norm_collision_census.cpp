// Enumerate all binary coefficient norms of weight at most five from primitive
// constant, monic trinomials of relative degree 3 <= m <= d, for 3 <= d <= 12.
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 12;
using Triangle = std::array<std::array<int, limit+1>, limit+1>;

class Field {
public:
    const int size;
    explicit Field(int d) : size(1 << d), exponent(2*(size-1)), logarithm(size) {
        // The first mask for which X runs through all nonzero residues is primitive.
        for (int mask=size+1; mask<2*size; mask+=2) {
            int value=1, i=0;
            do {
                exponent[i]=exponent[i+size-1]=value;
                logarithm[value]=i++;
                value <<= 1;
                if (value & size) value ^= mask;
            } while (value!=1 && i<size-1);
            if (value==1 && i==size-1) return;
        }
        throw std::logic_error("no primitive field modulus found");
    }
    int multiply(int a, int b) const {
        return !a || !b ? 0 : exponent[logarithm[a]+logarithm[b]];
    }
    bool represents_primitive_orbit(int b) const {
        if (std::gcd(logarithm[b], size-1) != 1) return false;
        int conjugate=multiply(b,b);
        while (conjugate>b) conjugate=multiply(conjugate,conjugate);
        return conjugate==b;
    }
private:
    std::vector<int> exponent, logarithm;
};

std::vector<std::pair<int,int>> norm_support(const Field& field, int d, int a, int b) {
    Triangle current{};
    current[0][0]=1;
    for (int k=0; k<d; ++k) {
        Triangle next{};
        for (int i=0; i<=k; ++i) {
            for (int j=0; i+j<=k; ++j) {
                int value=current[i][j];
                if (!value) continue;
                next[i+1][j] ^= value;
                next[i][j+1] ^= field.multiply(value,a);
                next[i][j] ^= field.multiply(value,b);
            }
        }
        current=next;
        a=field.multiply(a,a);
        b=field.multiply(b,b);
    }
    std::vector<std::pair<int,int>> support;
    for (int i=0; i<=d; ++i) {
        for (int j=0; i+j<=d; ++j) {
            if (current[i][j]>1) throw std::logic_error("nonbinary norm coefficient");
            if (current[i][j]) support.emplace_back(i,j);
        }
    }
    return support;
}
}

int main() {
    for (int d=3; d<=limit; ++d) {
        Field field(d);
        for (int b=1; b<field.size; ++b) {
            if (!field.represents_primitive_orbit(b)) continue;
            for (int a=1; a<field.size; ++a) {
                const auto support=norm_support(field,d,a,b);
                for (int m=3; m<=d; ++m) {
                    if (support.size()>static_cast<unsigned>(5+(d-m+1)*(d-m+2))) continue;
                    for (int s=1; s<m; ++s) {
                        if (std::gcd(m,s)!=1) continue;
                        std::bitset<limit*limit+1> terms;
                        for (auto [i,j]:support) terms.flip(m*i+s*j);
                        if (terms.count()>5) continue;
                        std::cout << d << ' ' << m << ' ' << s << ' ' << a << ' ' << b;
                        for (int e=0; e<=m*d; ++e) {
                            if (terms[e]) std::cout << ' ' << e;
                        }
                        std::cout << '\n';
                    }
                }
            }
        }
    }
}
