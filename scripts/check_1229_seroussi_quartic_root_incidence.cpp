// Scan a signed frontier for the quartic-root cross-ratio determinant.
// Build with c++ -O3 -std=c++17 -fopenmp. Arguments: [--translation] frontier.tsv hits.tsv.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr unsigned q = 1024, lambda = 284, sigma = 189, numerator = 6, constant = 246;
using Residue = std::array<unsigned, 4>;
uint16_t times[q][q], squares[q], inverses[q];

void init_base() {
    for (unsigned a = 0; a < q; ++a) {
        unsigned power = a;
        for (unsigned bit = 1; bit < q; bit *= 2) {
            for (unsigned i = 0; i < bit; ++i)
                times[a][bit + i] = times[a][i] ^ power;
            power <<= 1;
            if (power & q) power ^= 0x409;
        }
        squares[a] = times[a][a];
        for (unsigned b = 1; b < q; ++b)
            if (times[a][b] == 1) inverses[a] = b;
    }
}

struct Quartic {
    Residue modulus;

    explicit Quartic(uint64_t mask) {
        for (unsigned i = 0; i < 4; ++i) modulus[i] = (mask >> (10*i)) & (q-1);
    }

    Residue square(const Residue& a) const {
        std::array<unsigned, 7> out{};
        for (unsigned i = 0; i < 4; ++i) out[2*i] = squares[a[i]];
        for (int i = 6; i >= 4; --i)
            for (unsigned j = 0; j < 4; ++j)
                out[i-4+j] ^= times[modulus[j]][out[i]];
        return {out[0], out[1], out[2], out[3]};
    }

    Residue times_x(const Residue& a) const {
        return {times[modulus[0]][a[3]], a[0] ^ times[modulus[1]][a[3]],
                a[1] ^ times[modulus[2]][a[3]], a[2] ^ times[modulus[3]][a[3]]};
    }

    unsigned norm(const Residue& x) const {
        // The resultant of the monic quartic and x, by Euclidean division.
        std::array<unsigned,5> a{modulus[0],modulus[1],modulus[2],modulus[3],1};
        std::array<unsigned,5> b{x[0],x[1],x[2],x[3],0};
        unsigned result = 1;
        int m = 4, n = 3;
        while (n >= 0 && !b[n]) --n;
        while (n > 0) {
            for (int i = m; i >= n; --i) {
                unsigned scale = times[a[i]][inverses[b[n]]];
                for (int j = 0; j < n; ++j) a[i-n+j] ^= times[scale][b[j]];
            }
            int remainder_degree = n-1;
            while (remainder_degree >= 0 && !a[remainder_degree]) --remainder_degree;
            if (remainder_degree < 0) return 0;
            for (int j = remainder_degree; j < m; ++j) result = times[result][b[n]];
            a.swap(b);
            m = n;
            n = remainder_degree;
        }
        if (n < 0) return 0;
        for (int j = 0; j < m; ++j) result = times[result][b[0]];
        return result;
    }
};

bool norm_determinant(uint64_t mask, bool translation) {
    Quartic field(mask);
    Residue xq{0,1,0,0};
    for (unsigned i = 0; i < 10; ++i) xq = field.square(xq);
    const Residue xq_squared = field.square(xq);
    Residue hq;
    for (unsigned j = 0; j < 4; ++j) hq[j] = xq_squared[j] ^ xq[j] ^ (j ? 0 : constant);
    const Residue xhq = field.times_x(hq);
    if (translation) {
        // For the identity chart compare N(R(x)+1+x^q) and N(R(x)^q+x).
        // Their denominators h(x) and h(x)^q have the same norm.
        xq[0] ^= 1;
        const auto once = field.times_x(xq), twice = field.times_x(once);
        Residue left, right;
        for (unsigned j = 0; j < 4; ++j) {
            left[j] = times[constant][xq[j]] ^ once[j] ^ twice[j] ^ (j ? 0 : numerator);
            right[j] = xhq[j] ^ (j ? 0 : numerator);
        }
        return field.norm(left) == field.norm(right);
    }
    xq[0] ^= lambda;
    const Residue x_times = field.times_x(xq), x2_times = field.times_x(x_times);
    const Residue h{constant,1,1,0};
    Residue left, right;
    for (unsigned j = 0; j < 4; ++j) {
        unsigned coefficient = times[constant][xq[j]] ^ x_times[j] ^ x2_times[j];
        left[j] = times[numerator][xq[j]] ^ times[lambda^sigma][coefficient]
                  ^ times[sigma][times[lambda][h[j]] ^ (j ? 0 : numerator)];
        right[j] = times[sigma][xhq[j] ^ (j ? 0 : numerator)];
    }
    return field.norm(left) == field.norm(right);
}
} // namespace

int main(int argc, char** argv) {
    const bool translation = argc == 4 && std::string(argv[1]) == "--translation";
    if (argc != 3 && !translation) {
        std::cerr << "Usage: quartic-incidence [--translation] frontier.tsv hits.tsv\n";
        return 1;
    }
    init_base();
    std::ifstream input(argv[argc-2]);
    std::ofstream output(argv[argc-1]);
    if (!input || !output) return 2;
    std::vector<std::pair<uint64_t,int64_t>> rows;
    uint64_t mask, previous = 0;
    int64_t exponent;
    while (input >> mask >> exponent) {
        if (mask <= previous || !exponent) throw std::runtime_error("invalid signed frontier");
        previous = mask;
        if ((mask >> 40) == 1) rows.emplace_back(mask,exponent);
    }
    if (!input.eof()) return 2;
    std::vector<unsigned char> passes(rows.size());
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < rows.size(); ++i) passes[i] = norm_determinant(rows[i].first, translation);
    size_t count = 0;
    for (size_t i = 0; i < rows.size(); ++i) {
        if (passes[i]) {
            output << rows[i].first << ' ' << rows[i].second << '\n';
            ++count;
        }
    }
    std::cout << rows.size() << " quartics, " << count << " norm equalities\n";
    return output.good() ? 0 : 2;
}
