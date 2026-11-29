// Find small signed differences between two Frobenius orbits of integer residues.
// Input: modulus, bound, A count, B count, then normalized residues of A and B.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Wide = __int128_t;
constexpr int degree = 1229;
constexpr int bucket_bits = 77;
struct Center {
    Wide value;
    int label, shift, sign;
};
struct Match {
    int a, i, sign, b, j;
    Wide difference;
};

Wide number(const std::string &s) {
    if (s.empty() || s.size() > 34)
        throw std::invalid_argument("invalid integer width");
    Wide value = 0;
    for (char c : s) {
        if (c < '0' || c > '9')
            throw std::invalid_argument("invalid decimal input");
        value = 10 * value + c - '0';
    }
    return value;
}
std::string decimal(Wide x) {
    if (x < 0)
        return "-" + decimal(-x);
    std::string result;
    do {
        result += char('0' + x % 10);
        x /= 10;
    } while (x);
    std::reverse(result.begin(), result.end());
    return result;
}
Wide twice(Wide x, Wide modulus) {
    x += x;
    return x >= modulus ? x - modulus : x;
}
} // namespace

int main() {
    std::string modulus_s, bound_s, s;
    int na, nb;
    if (!(std::cin >> modulus_s >> bound_s >> na >> nb) || na < 1 || nb < 1)
        return 2;
    Wide modulus = number(modulus_s), bound = number(bound_s);
    if (modulus <= 0 || modulus >= (Wide(1) << 105) || bound <= 0 || 2 * bound >= modulus)
        return 2;
    size_t buckets = size_t((modulus - 1) >> bucket_bits) + 1;
    std::vector<uint64_t> occupied((buckets + 63) / 64);
    std::vector<Center> centers;
    auto add = [&](Wide c, int a, int i, int sign) {
        Wide lo = std::max(Wide(0), c - bound), hi = std::min(modulus - 1, c + bound);
        if (lo > hi)
            return;
        centers.push_back({c, a, i, sign});
        for (size_t b = size_t(lo >> bucket_bits); b <= size_t(hi >> bucket_bits); ++b)
            occupied[b / 64] |= uint64_t(1) << (b % 64);
    };
    for (int a = 0; a < na; ++a) {
        if (!(std::cin >> s))
            return 2;
        Wide start = number(s), x = start;
        if (start >= modulus)
            return 2;
        for (int i = 0; i < degree; ++i) {
            for (int sign : {1, -1}) {
                Wide c = sign == 1 ? x : (modulus - x) % modulus;
                add(c, a, i, sign);
                if (c < bound)
                    add(c + modulus, a, i, sign);
                if (c + bound >= modulus)
                    add(c - modulus, a, i, sign);
            }
            x = twice(x, modulus);
        }
        if (x != start)
            return 3;
    }
    std::sort(centers.begin(), centers.end(), [](auto a, auto b) { return a.value < b.value; });
    std::vector<Wide> values(nb);
    for (auto &x : values) {
        if (!(std::cin >> s) || (x = number(s)) >= modulus)
            return 2;
    }
    if (std::cin >> s)
        return 2;
    std::vector<std::vector<Match>> matches(nb);
#pragma omp parallel for schedule(static)
    for (int b = 0; b < nb; ++b) {
        Wide x = values[b];
        for (int j = 0; j < degree; ++j) {
            size_t bucket = size_t(x >> bucket_bits);
            if (occupied[bucket / 64] & (uint64_t(1) << (bucket % 64))) {
                auto p = std::lower_bound(centers.begin(), centers.end(), x - bound,
                                          [](auto c, Wide v) { return c.value < v; });
                for (; p != centers.end() && p->value <= x + bound; ++p)
                    matches[b].push_back({p->label, p->shift, p->sign, b, j, x - p->value});
            }
            x = twice(x, modulus);
        }
        if (x != values[b])
            throw std::logic_error("incomplete B orbit");
    }
    for (const auto &group : matches)
        for (auto m : group)
            std::cout << m.a << ' ' << m.i << ' ' << m.sign << ' ' << m.b << ' ' << m.j << ' '
                      << decimal(m.difference) << '\n';
    std::cout << "TOTAL " << na << ' ' << nb << '\n';
}
