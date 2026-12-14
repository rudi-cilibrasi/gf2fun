// g++ -std=c++17 -O3 -mavx2 -mgfni -fopenmp scripts/check_1229_q256_target.cpp -o target
// Each line gives the low binary mask, packed monic quartic and starting
// quadratic code. Return the first smooth compact candidate or 65536.
#include "q256_quartic_arithmetic.hpp"
using U = uint32_t;
unsigned product(unsigned a, unsigned b) {
    unsigned s = 0;
    for (; b; b >>= 1, a <<= 1)
        if (b & 1)
            s ^= a;
    return s;
}
unsigned basis[5][5];
void setup() {
    // Divided minors after substituting h/l and T and clearing l^3.
    for (unsigned i = 0; i <= 4; i++)
        for (unsigned j = i + 1; j <= 4; j++) {
            for (unsigned k = i; k < j; k++) {
                unsigned t = 1;
                for (unsigned l = 0; l < 3; l++)
                    t = product(t, l < k ? 0x67 : 4);
                basis[i][j] ^= t << (i + j - 1 - k);
            }
        }
    for (unsigned i = 0; i < 256; i++)
        for (unsigned j = 0; j < 256; j++) {
            unsigned t = product(i, j);
            for (int k = 14; k >= 8; k--)
                if (t >> k & 1)
                    t ^= 0x11b << (k - 8);
            mul[i][j] = t;
        }
}
inline void rem20(V *t, const V *m) {
    for (int j = 38; j >= 20; j--)
        for (int k = 0; k < 20; k++)
            t[j - 20 + k] ^= times(t[j], m[k]);
}
unsigned batch(U p, int start) {
    const V step = _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
    V u[] = {rep(p), rep(p >> 8), rep(p >> 16), rep(p >> 24), rep(1)};
    V v[] = {step ^ rep(start), rep(start >> 8), rep(1), rep(0), rep(0)};
    V m[21] = {};
    for (int i = 0; i < 3; i++)
        for (int j = i + 1; j <= 4; j++) {
            V x = times(u[i], v[j]) ^ times(u[j], v[i]);
            for (int k = 0; k <= 20; k++)
                if (basis[i][j] >> k & 1)
                    m[k] ^= x;
        }
    V r[20] = {}, s[20];
    r[16] = rep(1);
    for (int k = 5; k <= 32; k++) {
        V t[39] = {};
        for (int i = 0; i < 20; i++)
            t[2 * i] = times(r[i], r[i]);
        rem20(t, m);
        std::copy(t, t + 20, r);
        if (k == 24)
            std::copy(r, r + 20, s);
    }
    r[1] ^= rep(1);
    s[1] ^= rep(1);
    V t[39] = {}, bad = {};
    for (int i = 0; i < 20; i++)
        for (int j = 0; j < 20; j++)
            t[i + j] ^= times(r[i], s[j]);
    rem20(t, m);
    for (int i = 0; i < 20; i++)
        bad |= t[i];
    return _mm256_movemask_epi8(_mm256_cmpeq_epi8(bad, rep(0)));
}
struct Hit {
    U p, v;
};
int scan_traces(int first, int last, const char *prefix) {
    if (first < 0 || last > 20 || first >= last)
        return 2;
    std::vector<U> traces;
    for (U a = 0; a < 256; a++) {
        U b = a, t = 0, low = 255;
        for (int j = 0; j < 8; j++) {
            low = std::min(low, b);
            t ^= b;
            b = mul[b][b];
        }
        if (a == low && t == 1)
            traces.push_back(a);
    }
    traces.insert(traces.end(), {3, 6, 7, 8});
    for (auto a : traces)
        std::cout << a << " ";
    std::cout << std::endl;
    for (int index = first; index < last; index++) {
        U a = traces.at(index);
        std::vector<std::vector<Hit>> out(65536);
#pragma omp parallel for schedule(dynamic, 8)
        for (U i = 0; i < 65536; i++) {
            U p = (a << 24) | i;
            for (U k = 0; k < 65536; k += 32) {
                U pass = batch(p, k);
                while (pass) {
                    U j = __builtin_ctz(pass);
                    out[i].push_back({p, k + j});
                    pass &= pass - 1;
                }
            }
        }
        std::ofstream f(std::string(prefix) + std::to_string(index), std::ios::binary);
        for (auto &v : out)
            f.write((char *)v.data(), v.size() * sizeof(Hit));
        if (!f.flush())
            return 3;
        std::cout << index << " " << a << " " << f.tellp() / 8 << std::endl;
    }
    return 0;
}
int main(int argc, char **argv) {
    if (argc == 5 && std::string(argv[1]) == "--trace") {
        setup();
        return scan_traces(std::stoi(argv[2]), std::stoi(argv[3]), argv[4]);
    }
    if (argc != 2)
        return 2;
    setup();
    std::ifstream in(argv[1]);
    struct Trial {
        U h, p, n;
    };
    std::vector<Trial> trials;
    U h, p, start;
    while (in >> h >> p >> start)
        trials.push_back({h, p, start});
    if (!in.eof())
        return 3;
#pragma omp parallel for schedule(dynamic, 16)
    for (size_t i = 0; i < trials.size(); i++) {
        auto &a = trials[i];
        U begin = a.n;
        a.n = 65536;
        for (U k = begin & ~31U; k < 65536; k += 32) {
            unsigned pass = batch(a.p, k);
            if (k < begin)
                pass &= ~0U << (begin - k);
            if (pass) {
                a.n = k + __builtin_ctz(pass);
                break;
            }
        }
    }
    for (auto a : trials)
        std::cout << a.h << " " << a.p << " " << a.n << "\n";
}
