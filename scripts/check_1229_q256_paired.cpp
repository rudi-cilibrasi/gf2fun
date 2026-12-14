// g++ -O3 -std=c++17 -mavx2 -mgfni -fopenmp scripts/check_1229_q256_paired.cpp -o paired
// Each vector lane is one quadratic pullback over GF(256) with modulus 0x11b.
#include "q256_quartic_arithmetic.hpp"
#include <string>
inline void batch(bool extra, int a, int b, int c, int d, std::vector<Equation> &hits) {
    const V step = _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
    V v = step ^ rep(d);
    // Inputs a,b,c,d here denote pole, scale, cross coefficient and diagonal.
    // F(Y,Z)=A(Y)A(Z)*d + c*(A(Y)B(Z)+B(Y)A(Z)) + B(Y)B(Z)
    // A=T+a+b and B=(T+a)^2. Substitute T,h/l and clear l^2.
    V s = rep(a ^ b), e = rep(mul[a][a]), k = rep(c);
    V coord[] = {times(v, times(s, s)) ^ times(e, e),
                 times(v, s) ^ times(k, e),
                 times(k, s) ^ e,
                 v,
                 k,
                 rep(1)};
    // On the supplementary chart at infinity use A=1 and B=T^2+T/b.
    if (a == 255) {
        V r = rep(inv[b]);
        coord[0] = v;
        coord[1] = times(k, r);
        coord[2] = k;
        coord[3] = times(r, r);
        coord[4] = r;
    }
    constexpr int masks[] = {0x10, 0x1bc, 0x1455, 0x338, 0x2e5a, 0x5054};
    V m[15] = {}, r[14] = {}, u[14], w[14];
    for (int j = 0; j < 6; j++)
        for (int i = 0; i <= 14; i++)
            if (masks[j] >> i & 1)
                m[i] ^= coord[j];
    r[8] = rep(1);
    for (int k = 4; k <= 32; k++) {
        V t[27] = {};
        for (int i = 0; i < 14; i++)
            t[2 * i] = times(r[i], r[i]);
        reduce(t, m);
        std::copy(t, t + 14, r);
        if (k == 16)
            std::copy(r, r + 14, u);
        if (k == 24)
            std::copy(r, r + 14, w);
    }
    r[1] ^= rep(1);
    u[1] ^= rep(1);
    w[1] ^= rep(1);
    V t[27] = {};
    for (int i = 0; i < 14; i++)
        for (int j = 0; j < 14; j++)
            t[i + j] ^= times(r[i], w[j]);
    reduce(t, m);
    V bad = {};
    for (int i = 0; i < 14; i++)
        bad |= t[i];
    unsigned pass = _mm256_movemask_epi8(_mm256_cmpeq_epi8(bad, rep(0)));
    while (pass) {
        int lane = __builtin_ctz(pass);
        pass &= pass - 1;
        Poly f = {}, g = {}, h = {};
        for (int i = 0; i <= 14; i++)
            f[i] = reinterpret_cast<const Byte *>(m + i)[lane];
        for (int i = 0; i < 14; i++) {
            g[i] = reinterpret_cast<const Byte *>(r + i)[lane];
            h[i] = reinterpret_cast<const Byte *>(u + i)[lane];
        }
        Poly full = gcd(f, g), small = gcd(full, h);
        if ((!extra && d + lane == 0) || d + lane == mul[c][c])
            continue;
        Equation eq{(unsigned(a) << 24) | (b << 16) | (c << 8) | (d + lane), {}};
        if (degree(full) != degree(small))
            separate(quotient(full, small), eq.labels);
        hits.push_back(eq);
    }
}
int main(int argc, char **argv) {
    bool extra = argc == 3 && std::string(argv[2]) == "--extra";
    if (argc != 2 && !extra)
        return 2;
    for (int a = 0; a < 256; a++)
        for (int b = 0; b < 256; b++) {
            int x = a, y = b, z = 0;
            while (y) {
                if (y & 1)
                    z ^= x;
                x = (x << 1) ^ ((x & 128) ? 0x11b : 0);
                y >>= 1;
            }
            mul[a][b] = z;
            if (z == 1)
                inv[a] = b;
        }
    std::vector<int> pairs;
    for (int a = 0; a <= 255; a++) {
        int v = a;
        for (int i = 0; i < 4; i++)
            v = mul[v][v];
        if (extra != (a == 255 || v == a))
            continue;
        for (int b = 1; b < 256; b++) {
            int x = a, y = b, z = 256 * a + b;
            for (int i = 0; i < 7; i++) {
                if (a != 255)
                    x = mul[x][x];
                y = mul[y][y];
                z = std::min(z, 256 * x + y);
            }
            if (z == 256 * a + b)
                pairs.push_back(z);
        }
    }
    if (pairs.size() != (extra ? 579 : 7650))
        return 3;
    std::vector<std::vector<Equation>> partial(pairs.size());
#pragma omp parallel for schedule(dynamic)
    for (int j = 0; j < int(pairs.size()); j++) {
        for (int c = 0; c < 256; c++)
            for (int d = 0; d < 256; d += 32)
                batch(extra, pairs[j] / 256, pairs[j] % 256, c, d, partial[j]);
    }
    std::ofstream out(argv[1], std::ios::binary);
    long hist[4] = {};
    for (auto &part : partial)
        for (const auto &row : part) {
            out.write((const char *)&row, sizeof(row));
            int n = 0;
            for (auto x : row.labels)
                if (x)
                    n++;
            hist[n]++;
        }
    for (long x : hist)
        std::cout << x << " ";
    std::cout << "\n";
    return !out.flush();
}
