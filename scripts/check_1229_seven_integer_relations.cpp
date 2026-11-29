// Exact meet-in-the-middle comparison of two four-dimensional field product grids.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
#ifdef __GLIBCXX__
#include <parallel/algorithm>
#endif
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif
using namespace NTL;
using Word = std::uint64_t;
constexpr int degree = 1229, limbs = (degree + 63) / 64;
using Dimension = std::pair<Word, GF2X>;
using TraceBits = std::array<Word, limbs + 1>;
using ReverseWords = std::array<Word, limbs>;

GF2X read_polynomial() {
    ZZ m;
    if (!(std::cin >> m) || m <= 0)
        throw std::runtime_error("invalid binary polynomial");
    std::vector<unsigned char> b(NumBytes(m));
    BytesFromZZ(b.data(), m, b.size());
    return GF2XFromBytes(b.data(), b.size());
}
Word reverse_bits(Word w) {
    w = ((w >> 1) & 0x5555555555555555ULL) | ((w & 0x5555555555555555ULL) << 1);
    w = ((w >> 2) & 0x3333333333333333ULL) | ((w & 0x3333333333333333ULL) << 2);
    w = ((w >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((w & 0x0f0f0f0f0f0f0f0fULL) << 4);
    return __builtin_bswap64(w);
}
bool top_bit(const GF2X &z) { return IsOne(coeff(z, degree - 1)); }
Word direct(GF2X z, const GF2XModulus &f) {
    Word h = 0;
    for (int i = 0; i < 64; i++) {
        if (top_bit(z))
            h |= Word(1) << i;
        MulByXMod(z, z, f);
    }
    return h;
}
TraceBits form(GF2X z, const GF2XModulus &f) {
    // Bit j+1 is the top polynomial-basis coefficient of X^j*z.
    TraceBits data{};
    for (int j = 0; j < degree + 63; j++) {
        if (top_bit(z))
            data[(j + 1) / 64] |= Word(1) << ((j + 1) % 64);
        MulByXMod(z, z, f);
    }
    return data;
}
ReverseWords coordinates(const GF2X &z) {
    ReverseWords data{};
    for (long j = 0; j < z.xrep.length(); j++)
        data[j] = reverse_bits(z.xrep[j]);
    return data;
}
// For polynomial coefficients v_j the ith bit is sum_j v_j * lambda(X^(i+j)*u).
// Reversing each word of v makes the 64 sliding dot products coefficients of
// two carryless products. The extra leading zero bit in a aligns their words.
Word fingerprint(const TraceBits &a, const ReverseWords &b) {
#ifdef __PCLMUL__
    auto hi = _mm_setzero_si128(), lo = hi;
    for (int j = 0; j < limbs; j++) {
        auto v = _mm_cvtsi64_si128(b[j]);
        auto u = _mm_loadu_si128(reinterpret_cast<const __m128i *>(&a[j]));
        hi = _mm_xor_si128(hi, _mm_clmulepi64_si128(u, v, 0x00));
        lo = _mm_xor_si128(lo, _mm_clmulepi64_si128(u, v, 0x01));
    }
    return _mm_cvtsi128_si64(_mm_xor_si128(lo, _mm_srli_si128(hi, 8)));
#else
    Word out = 0;
    for (int j = 0; j < limbs; j++) {
        auto w = reverse_bits(b[j]);
        while (w) {
            int k = __builtin_ctzll(w);
            w &= w - 1;
            if (k == 63)
                out ^= a[j + 1];
            else
                out ^= (a[j] >> (k + 1)) | (a[j + 1] << (63 - k));
        }
    }
    return out;
#endif
}
std::vector<GF2X> products(const Dimension &a, const Dimension &b, const GF2X &start,
                           const GF2XModulus &f) {
    std::vector<GF2X> out(a.first * b.first);
    GF2X row = start;
    for (Word i = 0; i < a.first; i++) {
        GF2X z = row;
        for (Word j = 0; j < b.first; j++) {
            out[i * b.first + j] = z;
            MulMod(z, z, b.second, f);
        }
        MulMod(row, row, a.second, f);
    }
    return out;
}
struct Grid {
    GF2X start;
    std::array<Dimension, 4> dims;
    std::array<Word, 4> expected{};
    std::vector<GF2X> row_values, col_values;
    std::vector<TraceBits> rows;
    std::vector<ReverseWords> cols;
    void read(const GF2XModulus &f) {
        start = read_polynomial();
        for (auto &d : dims) {
            std::cin >> d.first;
            d.second = read_polynomial();
            if (!d.first)
                throw std::runtime_error("empty dimension");
        }
        for (int i = 0; i < 4; i++)
            if (!(std::cin >> expected[i]) || expected[i] >= dims[i].first)
                throw std::runtime_error("invalid control index");
        row_values = products(dims[0], dims[1], start, f);
        col_values = products(dims[2], dims[3], GF2X(1), f);
        rows.resize(row_values.size());
        cols.resize(col_values.size());
#pragma omp parallel for schedule(static)
        for (Word i = 0; i < rows.size(); i++)
            rows[i] = form(row_values[i], f);
        for (Word j = 0; j < cols.size(); j++)
            cols[j] = coordinates(col_values[j]);
        for (Word i : {Word(0), Word(rows.size() / 2), Word(rows.size() - 1)})
            for (Word j : {Word(0), Word(cols.size() / 2), Word(cols.size() - 1)})
                if (fingerprint(rows[i], cols[j]) !=
                    direct(MulMod(row_values[i], col_values[j], f), f))
                    throw std::runtime_error(
                        "bilinear fingerprint disagrees with field multiplication");
    }
    std::vector<Word> keys() const {
        std::vector<Word> keys(rows.size() * cols.size());
#pragma omp parallel for schedule(dynamic, 8)
        for (Word i = 0; i < rows.size(); i++)
            for (Word j = 0; j < cols.size(); j++)
                keys[i * cols.size() + j] = fingerprint(rows[i], cols[j]);
#ifdef __GLIBCXX__
        __gnu_parallel::sort(keys.begin(), keys.end());
#else
        std::sort(keys.begin(), keys.end());
#endif
        return keys;
    }
    Word expected_position() const {
        Word n = 0;
        for (int i = 0; i < 4; i++)
            n = n * dims[i].first + expected[i];
        return n;
    }
    GF2X value(Word pos, const GF2XModulus &f) const {
        return MulMod(row_values[pos / cols.size()], col_values[pos % cols.size()], f);
    }
    std::vector<Word> positions(Word key) const {
        std::vector<Word> out;
#pragma omp parallel for schedule(dynamic, 8)
        for (Word i = 0; i < rows.size(); i++)
            for (Word j = 0; j < cols.size(); j++)
                if (fingerprint(rows[i], cols[j]) == key) {
#pragma omp critical
                    out.push_back(i * cols.size() + j);
                }
        std::sort(out.begin(), out.end());
        return out;
    }
};
int main() {
    GF2XModulus f(read_polynomial());
    if (deg(f) != degree)
        throw std::runtime_error("incorrect modulus degree");
    Grid left, right;
    left.read(f);
    right.read(f);
    const Word li = left.expected_position(), ri = right.expected_position();
    GF2X target = left.value(li, f);
    if (target != right.value(ri, f))
        throw std::runtime_error("prescribed control is not an exact equality");
    const Word wanted = direct(target, f);
    for (const auto *grid : {&left, &right}) {
        const Word pos = grid->expected_position();
        if (fingerprint(grid->rows[pos / grid->cols.size()], grid->cols[pos % grid->cols.size()]) !=
            wanted)
            throw std::runtime_error("prescribed point has an incorrect fingerprint");
    }
    auto l = left.keys(), r = right.keys();
    Word shared = 0, shared_pairs = 0, exact = 0;
    for (Word i = 0, j = 0; i < l.size() && j < r.size();) {
        if (l[i] < r[j]) {
            ++i;
            continue;
        }
        if (r[j] < l[i]) {
            ++j;
            continue;
        }
        Word k = l[i], a = i, b = j;
        while (i < l.size() && l[i] == k)
            ++i;
        while (j < r.size() && r[j] == k)
            ++j;
        ++shared;
        if (i - a > (std::numeric_limits<Word>::max() - shared_pairs) / (j - b))
            throw std::runtime_error("too many equal fingerprints");
        shared_pairs += (i - a) * (j - b);
        if (k == wanted && i - a == 1 && j - b == 1) {
            ++exact;
            continue;
        }
        auto lx = left.positions(k), rx = right.positions(k);
        if (lx.size() != i - a || rx.size() != j - b)
            throw std::runtime_error("inconsistent key multiplicity");
        for (auto x : lx)
            for (auto y : rx)
                if (left.value(x, f) == right.value(y, f)) {
                    if (x != li || y != ri) {
                        std::cout << "additional field match " << x << " " << y << "\n";
                        return 2;
                    }
                    ++exact;
                }
    }
    if (exact != 1)
        throw std::runtime_error("prescribed exact match was lost");
    std::cout << l.size() << " " << r.size() << " " << shared << " " << shared_pairs << " " << exact
              << "\n";
}
