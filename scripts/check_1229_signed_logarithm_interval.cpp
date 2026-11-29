// Exact integer-exponent comparisons for signed words of weight at most four.
// The sorted two-term sums give the sharp minimum compatible with the known
// logarithms. Each remaining interval candidate is tested in the full field.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>
using namespace NTL;
using Wide = __uint128_t;
constexpr int n = 1229;
constexpr Wide parse(const char *s) {
    Wide v = 0;
    while (*s)
        v = v * 10 + (*s++ - '0');
    return v;
}
constexpr Wide M = parse("18155210416805005140772877421329");
std::string decimal_string(Wide v) {
    std::string s;
    do {
        s.push_back('0' + v % 10);
        v /= 10;
    } while (v);
    std::reverse(s.begin(), s.end());
    return s;
}
GF2X polynomial(ZZ v) {
    GF2X f;
    for (long i = 0; i < NumBits(v); i++)
        if (bit(v, i))
            SetCoeff(f, i);
    return f;
}
struct Pair {
    Wide z;
    short a, b;
};
std::vector<Pair> pair_residues(Wide lambda) {
    Wide t[n], z = lambda;
    for (int i = 0; i < n; i++) {
        t[i] = z;
        z = (2 * z) % M;
    }
    std::vector<Pair> v;
    v.reserve(3020883);
    auto add = [&](Wide x, int a, int b) { v.push_back({x >= M ? x - M : x, short(a), short(b)}); };
    add(0, 0, 0);
    for (int i = 0; i < n; i++) {
        add(t[i], i + 1, 0);
        add(M - t[i], -i - 1, 0);
        for (int j = i + 1; j < n; j++) {
            add(t[i] + t[j], i + 1, j + 1);
            add(t[i] + M - t[j], i + 1, -j - 1);
            add(M - t[i] + t[j], -i - 1, j + 1);
            add(2 * M - t[i] - t[j], -i - 1, -j - 1);
        }
    }
    std::sort(v.begin(), v.end(), [](const Pair &a, const Pair &b) { return a.z < b.z; });
    return v;
}
struct Window {
    std::vector<std::vector<GF2X>> table;
    static constexpr int bits = 11, radix = 1 << bits;
    explicit Window(GF2X v, const GF2XModulus &f) {
        for (int i = 0; i < 105; i += bits) {
            table.emplace_back(radix);
            auto &t = table.back();
            set(t[0]);
            for (int j = 1; j < radix; j++)
                t[j] = MulMod(t[j - 1], v, f);
            v = MulMod(t.back(), v, f);
        }
    }
    GF2X power(Wide z, const GF2XModulus &f) const {
        GF2X v;
        set(v);
        for (size_t i = 0; z; i++, z >>= bits) {
            int d = z & (radix - 1);
            if (d)
                MulMod(v, v, table[i][d], f);
        }
        return v;
    }
};
struct Powers {
    std::array<GF2X, 2 * n + 1> t;
    Powers(GF2X v, const GF2XModulus &f) {
        set(t[n]);
        auto u = InvMod(v, f.val());
        for (int i = 1; i <= n; i++) {
            t[n + i] = v;
            t[n - i] = u;
            SqrMod(v, v, f);
            SqrMod(u, u, f);
        }
    }
    GF2X combine(const Pair &a, const Pair &b, const GF2XModulus &f) const {
        GF2X out = t[n + a.a];
        if (a.b)
            MulMod(out, out, t[n + a.b], f);
        if (b.a)
            MulMod(out, out, t[n - b.a], f);
        if (b.b)
            MulMod(out, out, t[n - b.b], f);
        return out;
    }
};
// Fix one partition of a signed support. The upper endpoint receives its
// first two positions, or its only position for a word of length one.
bool canonical(const Pair &upper, const Pair &lower) {
    return upper.a && (!lower.a || (upper.b && std::abs(upper.b) < std::abs(lower.a)));
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 1;
    int u = std::stoi(argv[2]), v = std::stoi(argv[3]);
    const Wide limit = parse(argv[4]);
    if (u < 0 || u > 2 || v < 0 || v > 2 || u == v)
        throw std::runtime_error("invalid ordered pair");
    if (!limit || limit >= M / 2)
        throw std::runtime_error("cutoff");
    std::ifstream in(argv[1]);
    ZZ field, records[3];
    in >> field >> records[0] >> records[1] >> records[2];
    std::string exps[3][3];
    for (auto &row : exps)
        for (auto &x : row)
            in >> x;
    if (!in)
        throw std::runtime_error("model");
    GF2XModulus f(polynomial(field));
    Powers left(polynomial(records[u]), f);
    Window right(polynomial(records[v]), f);
    auto x = pair_residues(parse(exps[u][v].c_str()));
    unsigned long long scanned = 0, checked = 0, hits = 0;
    size_t length = x.size(), distinct = 1;
    Wide minimum = M + x.front().z - x.back().z;
    const ZZ group = power2_ZZ(n) - 1;
    auto signed_power = [](int term) -> ZZ {
        if (!term)
            return ZZ(0);
        auto z = power2_ZZ(std::abs(term) - 1);
        return term < 0 ? -z : z;
    };
    for (size_t i = 1; i < length; i++)
        if (x[i].z != x[i - 1].z) {
            minimum = std::min(minimum, x[i].z - x[i - 1].z);
            distinct++;
        } else {
            const auto &a = x[i], &b = x[i - 1];
            if ((signed_power(a.a) + signed_power(a.b) - signed_power(b.a) - signed_power(b.b)) %
                    group !=
                0)
                throw std::runtime_error("a nonzero signed word vanishes in the projection");
        }
    std::cout << "minimum " << u << " " << v << " " << length << " " << distinct << " "
              << decimal_string(minimum) << std::endl;
#pragma omp parallel for schedule(static) reduction(+ : scanned, checked, hits)
    for (size_t i = 0; i < length; i++) {
        for (size_t k = i + 1; k < i + length; k++) {
            size_t j = k < length ? k : k - length;
            Wide diff = (k < length ? 0 : M) + x[j].z - x[i].z;
            if (diff > limit)
                break;
            if (!diff)
                continue;
            scanned++;
            if (!canonical(x[j], x[i]))
                continue;
            checked++;
            if (left.combine(x[j], x[i], f) == right.power(diff, f)) {
                hits++;
#pragma omp critical
                std::cout << "MATCH " << u << " " << v << " " << decimal_string(diff) << " "
                          << x[j].a << " " << x[j].b << " " << -x[i].a << " " << -x[i].b
                          << std::endl;
            }
        }
    }
    std::cout << "summary " << u << " " << v << " " << decimal_string(limit) << " " << scanned
              << " " << checked << " " << hits << std::endl;
}
