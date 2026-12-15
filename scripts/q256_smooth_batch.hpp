#pragma once
// Include after the divided-minor basis and field arithmetic.
template <int D> inline void reduce(V *t, const V *m) {
    for (int j = 2 * D - 2; j >= D; j--)
        for (int k = 0; k < D; k++)
            t[j - D + k] ^= times(t[j], m[k]);
}
// Shift adds T^2 to the cubic denominator for the second family of pencils.
template <int D, bool Shift = false> unsigned batch(U p, int start) {
    const V step = _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
    V u[] = {rep(p), rep(p >> 8), rep(p >> 16), rep(p >> 24), rep(1)};
    V v[] = {step ^ rep(start), rep(start >> 8), rep(D == 20 || Shift), rep(D == 21), rep(0)};
    V m[D + 1] = {};
    for (int i = 0; i < D - 17; i++)
        for (int j = i + 1; j <= 4; j++) {
            V x = times(u[i], v[j]) ^ times(u[j], v[i]);
            for (int k = 0; k <= D; k++)
                if (basis[i][j] >> k & 1)
                    m[k] ^= x;
        }
    V r[D] = {}, s[D];
    r[16] = rep(1);
    for (int k = 5; k <= 32; k++) {
        V t[2 * D - 1] = {};
        for (int i = 0; i < D; i++)
            t[2 * i] = times(r[i], r[i]);
        reduce<D>(t, m);
        std::copy(t, t + D, r);
        if (k == 24)
            std::copy(r, r + D, s);
    }
    r[1] ^= rep(1);
    s[1] ^= rep(1);
    V t[2 * D - 1] = {}, bad = {};
    for (int i = 0; i < D; i++)
        for (int j = 0; j < D; j++)
            t[i + j] ^= times(r[i], s[j]);
    reduce<D>(t, m);
    for (int i = 0; i < D; i++)
        bad |= t[i];
    return _mm256_movemask_epi8(_mm256_cmpeq_epi8(bad, rep(0)));
}
