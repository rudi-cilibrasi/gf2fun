// Read a,b,c,missing_mask CSV and emit the minimum opposite-parity chart genus
// for each degree-1229 support. Build with c++ -O3 -std=c++17 ... -lntl.
#include <NTL/GF2X.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>

namespace {
constexpr int degree = 1229;
constexpr int words = (2 * degree + 64) / 64;

int endpoint_conductor(int d, int e, int o) {
    std::array<uint64_t, words> bits{};
    int highest_word = -1;
    for (int start : {e, o}) {
        for (int j = start; j > 0; j -= 2 * d) {
            int reduced = j >> __builtin_ctz(static_cast<unsigned>(j));
            int i = reduced / 64;
            highest_word = std::max(highest_word, i);
            bits[i] ^= uint64_t(1) << (reduced % 64);
        }
    }
    for (int i = highest_word; i >= 0; --i) {
        if (bits[i]) return 64*i + 64 - __builtin_clzll(bits[i]);
    }
    return 0;
}

int finite_conductor(int d, int e, int o, bool mixed) {
    if (!(d & 1)) {
        if (mixed) return 2*d;
        int leading = 2*(d & -d), m = 2*d/leading;
        int delta = std::abs(o-e);
        int aligned = std::gcd(m,delta);
        int remaining = std::max(0,leading-(delta & -delta));
        if (remaining == 2) return leading*(m-aligned) + 2*(aligned-std::gcd(aligned,e));
        return leading*(m-aligned) + remaining*aligned;
    }
    if (!mixed && !(e%2)) return 2*(d-std::gcd(d,e-o));
    const auto residue = [d](int i) { return (i % d + d) % d; };
    std::array<int, 4> terms{residue(e), residue(o), residue(2*o), residue(2*e)};
    int size = mixed ? 3 : 4;
    std::sort(terms.begin(), terms.begin()+size);
    int count = 0;
    for (int i=0; i<size;) {
        int j=i+1;
        while (j<size && terms[j]==terms[i]) ++j;
        if ((j-i)%2) terms[count++]=terms[i];
        i=j;
    }
    if (!count) return 0;
    if (count==1) return 2*d;
    if (count==2) return 2*(d-std::gcd(d,terms[1]-terms[0]));
    int first=terms[0], scale=d;
    for (int i=1;i<count;++i) scale=std::gcd(scale,terms[i]-first);
    NTL::GF2X binomial, residue_polynomial;
    NTL::SetCoeff(binomial, 0);
    NTL::SetCoeff(binomial, d/scale);
    for (int i=0;i<count;++i) NTL::SetCoeff(residue_polynomial,(terms[i]-first)/scale);
    return 2*(d-scale*NTL::deg(NTL::GCD(binomial,residue_polynomial)));
}

int minimum(const std::array<int, 5>& support, bool all_parities, bool &disconnected) {
    int best = std::numeric_limits<int>::max();
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            if (i == j) continue;
            int shift = 2 * support[j] - support[i];
            for (int k = 0; k < 5; ++k) {
                if (k == i || k == j) continue;
                std::array<int, 2> free{};
                int count = 0;
                for (int l = 0; l < 5; ++l) {
                    if (l != i && l != j && l != k) free[count++] = support[l] - shift;
                }
                int delta = support[k] - support[j];
                int v = std::gcd(delta, std::gcd(free[0], free[1]));
                if (delta < 0) v = -v;
                int d = delta/v, e = free[0]/v, o = free[1]/v;
                bool mixed = (e-o) % 2 != 0;
                if (!mixed && !all_parities) continue;
                if (mixed && e % 2) std::swap(e,o);
                int lower = mixed ? (d % 2 ? 2*((d+2)/3) : 2*d) : 0;
                if (lower/2-1 >= best) continue;
                int ends = endpoint_conductor(d, -e, -o)
                         + endpoint_conductor(d, e-2*d, o-2*d);
                if ((lower+ends)/2-1 >= best) continue;
                int g = (finite_conductor(d,e,o,mixed) + ends)/2-1;
                if (g < 0) disconnected = true;
                else best = std::min(best,g);
            }
        }
    }
    if (best == std::numeric_limits<int>::max()) throw std::runtime_error("no mixed chart");
    return best;
}
}

int main(int argc, char **argv) {
    bool all_parities = argc == 2 && std::string(argv[1]) == "--all-parities";
    if (argc > 1 && !all_parities) return 2;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string row;
    while (std::getline(std::cin, row)) {
        if (row == "a,b,c,missing_mask") continue;
        std::replace(row.begin(), row.end(), ',', ' ');
        std::istringstream in(row);
        int a, b, c, missing;
        if (!(in >> a >> b >> c >> missing) || !(0 < a && a < b && b < c && c < degree))
            throw std::runtime_error("invalid degree-1229 support");
        bool disconnected = false;
        std::cout << minimum({0,a,b,c,degree},all_parities,disconnected);
        if (all_parities) std::cout << ' ' << disconnected;
        std::cout << '\n';
    }
    return std::cin.bad() || !std::cout;
}
