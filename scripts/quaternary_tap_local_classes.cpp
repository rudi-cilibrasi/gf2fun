// Enumerate the tap residues surviving the complete relative-degree-d test.
// Output one count for each residue modulo gcd(4^d-1, separator).
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Bezout {
    int gcd;
    int inverse;
};

static Bezout reduce_congruence(int a, int modulus) {
    int r = modulus, next_r = a;
    int64_t s = 0, next_s = 1;
    while (next_r != 0) {
        int q = r / next_r;
        int remainder = r - q * next_r;
        int64_t coefficient = s - q * next_s;
        r = next_r;
        next_r = remainder;
        s = next_s;
        next_s = coefficient;
    }
    return {r, static_cast<int>(s)};
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "usage: quaternary_tap_local_classes relative-degree primitive-mask separator [probe ...]\n";
        return 1;
    }
    int degree = std::stoi(argv[1]), modulus = std::stoi(argv[2], nullptr, 0);
    int separator = std::stoi(argv[3]);
    if (degree < 1 || degree > 13 || separator <= 0)
        throw std::invalid_argument("degree must be in [1,13] and separator must be positive");
    int size = 1 << (2 * degree), order = size - 1;
    if (modulus < size || modulus >= 2 * size || (modulus & 1) == 0)
        throw std::invalid_argument("incorrect binary field modulus");
    auto next = [size, modulus](int x) {
        x <<= 1;
        return (x & size) ? x ^ modulus : x;
    };
    std::vector<int> log(size);
    int x = 1;
    for (int i = 0; i < order; ++i) {
        if (i && x == 1) throw std::runtime_error("short multiplicative cycle");
        log[x] = i;
        x = next(x);
    }
    if (x != 1) throw std::runtime_error("incorrect field period");
    std::vector<bool> excluded(order/3);
    x = next(1);
    for (int i = 1; i < order; ++i, x = next(x)) {
        int j = log[1 ^ x] - order / 3;
        // First impose v=3w+2.  The original congruence is iv=j mod order.
        j -= 2*i;
        if (j % 3) continue;
        int n = order / 3;
        auto [g, inverse] = reduce_congruence(i % n, n);
        j /= 3;
        if (j % g) continue;
        int step = n / g;
        int start = (static_cast<int64_t>(inverse) * (j/g)) % step;
        if (start < 0) start += step;
        for (int w = start; w < n; w += step) excluded[w] = true;
    }
    int common = std::gcd(order, separator);
    std::vector<int> counts(common);
    for (int w = 0; w < order/3; ++w)
        if (!excluded[w]) ++counts[(3*w+2) % common];
    for (int count : counts) std::cout << count << '\n';
    for (int i = 4; i < argc; ++i) {
        int v = std::stoi(argv[i]) % order;
        if (v < 0) v += order;
        if (v % 3 != 2) throw std::invalid_argument("probe is outside the tap class");
        std::cout << !excluded[(v-2)/3] << '\n';
    }
}
