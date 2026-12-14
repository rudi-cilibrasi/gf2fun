// g++ -std=c++17 -O3 -mavx2 -mgfni -fopenmp scripts/check_1229_q256_completion.cpp -o completion
#include "q256_quartic_arithmetic.hpp"
using U = uint32_t;
struct Row {
    U chart, code, h[3];
};
static_assert(sizeof(Row) == 20);
Byte sq[256];
bool short_orbit[256];

bool least(U key) {
    U x = key;
    for (int j = 0; j < 7; j++) {
        U y = 0;
        for (int i = 0; i < 32; i += 8)
            y |= U(sq[Byte(x >> i)]) << i;
        if (y < key)
            return false;
        if (y == key)
            return true;
        x = y;
    }
    return true;
}

template <int Chart> void batch(U a, U b, U c, U d, std::vector<Row> &hits) {
    const V step = _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
    V z = {}, one = rep(1), v = rep(d) ^ step;
    V coord[6] = {};
    if constexpr (Chart == 0) {
        coord[0] = times(rep(a), v) ^ rep(mul[b][c]);
        coord[1] = rep(a);
        coord[2] = rep(b);
        coord[3] = rep(c);
        coord[4] = v;
        coord[5] = one;
    } else if constexpr (Chart == 1) {
        coord[0] = v;
        coord[1] = rep(mul[b][c]);
        coord[2] = rep(b);
        coord[3] = rep(c);
        coord[4] = one;
    } else if constexpr (Chart == 2 || Chart == 3) {
        coord[0] = v;
        coord[1] = rep(c);
        coord[Chart] = one;
    } else {
        coord[0] = v;
        coord[1] = one;
    }
    constexpr U basis[] = {0x10, 0x1bc, 0x176d, 0x338, 0x2e5a, 0x5054};
    constexpr int shift[] = {0, 1, 2, 5, 6};
    V m[15] = {}, r[14] = {}, s[14], w[14];
    for (int j = 0; j < 6; j++)
        for (int i = shift[Chart]; i <= 14; i++)
            if ((basis[j] << shift[Chart]) >> i & 1)
                m[i] ^= coord[j];
    r[8] = one;
    for (int k = 4; k <= 32; k++) {
        V t[27] = {};
        for (int i = 0; i < 14; i++)
            t[2 * i] = times(r[i], r[i]);
        reduce(t, m);
        std::copy(t, t + 14, r);
        if (k == 16)
            std::copy(r, r + 14, s);
        if (k == 24)
            std::copy(r, r + 14, w);
    }
    r[1] ^= one;
    s[1] ^= one;
    w[1] ^= one;
    V t[27] = {};
    for (int i = 0; i < 14; i++)
        for (int j = 0; j < 14; j++)
            t[i + j] ^= times(r[i], w[j]);
    reduce(t, m);
    V old = {};
    for (int i = 0; i < 14; i++)
        old |= t[i];
    for (int k = 0; k < 4; k++) {
        V tmp[27] = {};
        for (int i = 0; i < 14; i++)
            tmp[2 * i] = times(t[i], t[i]);
        reduce(tmp, m);
        std::copy(tmp, tmp + 14, t);
    }
    V bad = {};
    for (int i = 0; i < 14; i++)
        bad |= t[i];
    U pass = _mm256_movemask_epi8(_mm256_cmpeq_epi8(bad, z));
    if (Chart == 0 && !short_orbit[a])
        pass &= ~U(_mm256_movemask_epi8(_mm256_cmpeq_epi8(old, z)));
    while (pass) {
        int lane = __builtin_ctz(pass);
        pass &= pass - 1;
        U key = (a << 24) | (b << 16) | (c << 8) | (d + lane);
        if (!least(key))
            continue;
        Poly f = {}, g = {}, h = {};
        for (int i = 0; i <= 14; i++)
            f[i] = reinterpret_cast<const Byte *>(m + i)[lane];
        for (int i = 0; i < 14; i++) {
            g[i] = reinterpret_cast<const Byte *>(r + i)[lane];
            h[i] = reinterpret_cast<const Byte *>(s + i)[lane];
        }
        if (f[14] != 1)
            throw std::runtime_error("leading coefficient");
        Poly all = gcd(f, g), quartics = quotient(all, gcd(all, h));
        if (degree(quartics) == 0)
            continue;
        Row row{Chart, key, {}};
        int used = 0;
        while (degree(quartics) > 0) {
            int n = degree(quartics);
            if (n % 4 || used + n / 4 > 3)
                throw std::runtime_error("quartic count");
            separate(quartics, row.h + used);
            used += n / 4;
            f = quotient(f, quartics);
            quartics = gcd(f, quartics);
        }
        hits.push_back(row);
    }
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++) {
            int v = 0;
            for (int i = 7; i >= 0; i--)
                v = (v << 1) ^ (v & 128 ? 0x11b : 0) ^ ((b >> i & 1) ? a : 0);
            mul[a][b] = v;
            if (v == 1)
                inv[a] = b;
            if (a == b)
                sq[a] = v;
        }
    std::vector<std::pair<U, U>> jobs;
    for (U a = 0; a < 256; a++) {
        short_orbit[a] = sq[sq[sq[sq[a]]]] == a;
        for (U b = 0; b < 256; b++)
            if (least(a * 256 + b))
                jobs.emplace_back(a, b);
    }
    std::vector<std::vector<Row>> out(jobs.size());
#pragma omp parallel for schedule(dynamic, 4)
    for (U i = 0; i < jobs.size(); i++) {
        auto [a, b] = jobs[i];
        for (U c = 0; c < 256; c++)
            for (U d = 0; d < 256; d += 32) {
                batch<0>(a, b, c, d, out[i]);
                if (a == 0)
                    batch<1>(a, b, c, d, out[i]);
                if (a == 0 && b == 0) {
                    batch<2>(a, b, c, d, out[i]);
                    batch<3>(a, b, c, d, out[i]);
                    if (!c)
                        batch<4>(a, b, c, d, out[i]);
                }
            }
    }
    std::ofstream stream(argv[1], std::ios::binary);
    U counts[5] = {};
    for (auto &part : out) {
        stream.write((char *)part.data(), part.size() * sizeof(Row));
        for (auto &r : part)
            counts[r.chart]++;
    }
    for (auto n : counts)
        std::cout << n << " ";
    std::cout << std::endl;
    return !stream.flush();
}
