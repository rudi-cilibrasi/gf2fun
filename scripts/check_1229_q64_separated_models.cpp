// c++ -O3 -std=c++17 check_1229_q64_separated_models.cpp -o q64-models
#include <array>
#include <cstdint>
#include <iostream>

using Word = std::uint64_t;
constexpr int degree = 1229;
constexpr int height = 19;

// Return the coefficient masks of a rank-two decomposition, or reject.
bool decompose(const std::array<Word, 21>& rows, Word& p, Word& q, Word& u, Word& v) {
    for (int j = 0; j <= height; ++j) {
        Word row = rows[j];
        if (row >> (height + 1)) return false;
        if (!row) continue;
        if (!u) u = row;
        if (row == u) {
            p |= Word(1) << j;
            continue;
        }
        if (!v) v = row;
        if (row == v) {
            q |= Word(1) << j;
        } else if (row == (u ^ v)) {
            p |= Word(1) << j;
            q |= Word(1) << j;
        } else {
            return false;
        }
    }
    return !rows[20] && u && v;
}

int main() {
    int a, b, c, count = 0;
    while (std::cin >> a >> b >> c) {
        if (!(0 < a && a < b && b < c && c < degree)) return 1;
        ++count;
        for (Word multiplier = 1; multiplier < 128; ++multiplier) {
            std::array<Word, 21> rows{};
            for (int exponent : {0, a, b, c, degree}) {
                const int shift = exponent % 64;
                rows[exponent / 64] ^= multiplier << shift;
                if (shift) rows[exponent / 64 + 1] ^= multiplier >> (64 - shift);
            }
            Word p = 0, q = 0, u = 0, v = 0;
            if (decompose(rows, p, q, u, v)) {
                std::cout << a << ' ' << b << ' ' << c << ' ' << multiplier
                          << ' ' << p << ' ' << q << ' ' << u << ' ' << v << '\n';
            }
        }
    }
    if (!std::cin.eof()) return 1;
    std::cout << "TOTAL " << count << '\n';
}
