// Enumerate all affine lines, norm circles and finite vertical fibres in the two F4 quintic models.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int size = 65536, order = size - 1, q = 256;
using Polynomial = std::array<int, 7>;
struct Field {
    std::array<int, 2 * order> exp{};
    std::array<int, size> log{}, fourth{}, conjugate{}, subfield_index{};
    std::array<int, 4> coefficient{};
    std::vector<int> subfield, representatives;
    Field() {
        int z = 1;
        for (int i = 0; i < order; ++i) {
            exp[i] = exp[i + order] = z;
            log[z] = i;
            z <<= 1;
            if (z >= size)
                z ^= 0x1100b;
        }
        if (z != 1)
            throw std::runtime_error("field generator fails");
        for (int i = 0; i < order; ++i)
            if (log[exp[i]] != i)
                throw std::runtime_error("short generator orbit");
        coefficient = {0, 1, exp[order / 3], exp[order / 3] ^ 1};
        subfield_index.fill(-1);
        for (int x = 0; x < size; ++x) {
            fourth[x] = x ? exp[(4 * log[x]) % order] : 0;
            conjugate[x] = x ? exp[(q * log[x]) % order] : 0;
            if (conjugate[x] == x) {
                subfield_index[x] = subfield.size();
                subfield.push_back(x);
            }
        }
        for (int x = 0; x < size; ++x) {
            int y = x;
            do {
                y = fourth[y];
            } while (y > x);
            if (y == x)
                representatives.push_back(x);
        }
    }
    int mul(int a, int b) const { return a && b ? exp[log[a] + log[b]] : 0; }
    int inverse(int a) const {
        if (!a)
            throw std::runtime_error("zero inverse");
        return exp[order - log[a]];
    }
    int evaluate(const Polynomial &p, int n, int x) const {
        int value = 0;
        for (int j = n; j >= 0; --j)
            value = mul(value, x) ^ p[j];
        return value;
    }
    bool divide_linear(Polynomial &p, int n, int root) const {
        Polynomial quotient{};
        int value = p[n];
        for (int j = n; j > 0; --j) {
            quotient[j - 1] = value;
            value = p[j - 1] ^ mul(value, root);
        }
        if (value)
            return false;
        p = quotient;
        return true;
    }
    std::uint32_t quadratic_label(const Polynomial &p) const {
        const int scale = inverse(p[2]);
        int a = mul(scale, p[0]), b = mul(scale, p[1]);
        std::uint32_t label = UINT32_MAX;
        for (int j = 0; j < 8; ++j) {
            label = std::min(label, (std::uint32_t(a) << 16) | std::uint32_t(b));
            a = fourth[a];
            b = fourth[b];
        }
        return label;
    }
    int orbit_length(int b, int s) const {
        int v = b, w = s, len = 0;
        do {
            v = fourth[v];
            w = fourth[w];
            ++len;
            if (v == b && w < s)
                return 0;
        } while (v != b || w != s);
        return len;
    }
};
int degree(const Polynomial &p) {
    for (int j = 6; j >= 0; --j)
        if (p[j])
            return j;
    return -1;
}

struct Model {
    const Field &field;
    Polynomial a{}, b{};
    std::array<int, size> values{};
    Model(const Field &f, int top, int bottom) : field(f) {
        for (int j = 0; j < 6; ++j) {
            a[j] = f.coefficient[(top >> (2 * j)) & 3];
            b[j] = f.coefficient[(bottom >> (2 * j)) & 3];
        }
        for (int z = 0; z < size; ++z) {
            const int denominator = f.evaluate(b, 5, z);
            values[z] = denominator ? f.mul(f.evaluate(a, 5, z), f.inverse(denominator)) : -1;
        }
    }
    Polynomial compact(char kind, int t, int s) const {
        const auto &f = field;
        Polynomial p{};
        for (int j = 0; j < 6; ++j) {
            if (kind == 'V')
                p[j] = a[j] ^ f.mul(t, b[j]);
            if (kind == 'A') {
                p[j] ^= f.mul(t, a[j]) ^ f.mul(s, b[j]);
                p[j + 1] ^= f.mul(f.conjugate[t], b[j]);
            }
            if (kind == 'C') {
                const int e = a[j] ^ f.mul(f.conjugate[t], b[j]);
                p[j] ^= f.mul(t, e) ^ f.mul(s, b[j]);
                p[j + 1] ^= e;
            }
        }
        return p;
    }
    void emit(char kind, int t, int s, const std::vector<int> &roots) const {
        const int len = field.orbit_length(t, s);
        if (!len)
            return;
        auto p = compact(kind, t, s);
        const int n = degree(p);
        if (roots.empty() && n > 2)
            return;
        int d = n;
        std::vector<std::pair<int, int>> factors;
        for (int z : roots) {
            int e = 0;
            while (d > 0 && field.divide_linear(p, d, z)) {
                --d;
                ++e;
            }
            if (!e)
                throw std::runtime_error("listed root fails");
            factors.emplace_back(z, e);
        }
        if (d != 0 && d != 2)
            return;
        const bool ordinary = kind == 'C' && n == 6 && roots.size() == 6 && values[t] >= 0;
        std::cout << kind << ' ' << t << ' ' << s << ' ' << len << ' ' << n << ' ' << ordinary
                  << ' ' << d << ' ' << (d == 2 ? field.quadratic_label(p) : 0) << ' '
                  << factors.size();
        for (auto [z, e] : factors)
            std::cout << ' ' << z << ' ' << e;
        std::cout << '\n';
    }
    void enumerate() const {
        const auto &f = field;
        std::vector<std::vector<int>> fibres(size);
        for (int z = 0; z < size; ++z)
            if (values[z] >= 0)
                fibres[values[z]].push_back(z);
        for (int t : f.representatives)
            emit('V', t, 0, fibres[t]);

        for (int t : f.representatives) {
            if (!t || f.mul(t, f.conjugate[t]) != 1)
                continue;
            std::array<std::vector<int>, q> roots;
            for (int z = 0; z < size; ++z)
                if (values[z] >= 0) {
                    int s = f.mul(t, values[z]) ^ f.mul(f.conjugate[t], z), i = f.subfield_index[s];
                    if (i >= 0)
                        roots[i].push_back(z);
                }
            for (int s : f.subfield)
                emit('A', t, s, roots[f.subfield_index[s]]);
        }
        for (int t : f.representatives) {
            std::array<std::vector<int>, q> roots;
            for (int z = 0; z < size; ++z)
                if (values[z] >= 0) {
                    int s = f.mul(z ^ t, values[z] ^ f.conjugate[t]), i = f.subfield_index[s];
                    if (s && i >= 0)
                        roots[i].push_back(z);
                }
            for (int s : f.subfield)
                if (s) {
                    auto &r = roots[f.subfield_index[s]];
                    if (values[t] < 0)
                        r.push_back(t);
                    emit('C', t, s, r);
                }
        }
    }
};
} // namespace
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    const int top = std::stoi(argv[1]), bottom = std::stoi(argv[2]);
    if (!((top == 2935 && bottom == 320) || (top == 1730 && bottom == 1028)))
        return 1;
    std::ios_base::sync_with_stdio(false);
    const Field field;
    const Model model(field, top, bottom);
    model.enumerate();
}
