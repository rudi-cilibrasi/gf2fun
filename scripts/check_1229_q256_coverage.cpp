// g++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_q256_coverage.cpp -o coverage
// Arguments: paired extra cubic joint missing projected pivots [block [trace-table [map-prefix]]]
// Alternative: --tail paired extra trace-table roots labels rows
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include "q256_bulk_rows.hpp"
using U = uint32_t;
using L = uint64_t;
using B = unsigned char;
void check(bool x) {
    if (!x)
        throw std::runtime_error("check failed");
}
B m[256][256], inv[256], tr[256], s[256], ts[256][128], wi[256], ws[128];
// Return the binary norm mask and the packed monic quartic over F_256.
// The supplementary pole code 255 denotes infinity.
U norm(B a, B b, B t, B w, U &poly) {
    B n = inv[m[s[t]][w]], j = m[t][n], k = m[1 ^ m[b][t]][n];
    B f[5] = {B(s[s[a]] ^ m[j][m[a][s[a]]] ^ m[k][s[a]] ^ m[s[b]][n]), m[j][s[a]], B(k ^ m[j][a]),
              j, 1};
    if (a == 255) {
        B q = inv[s[b]];
        f[0] = m[q][inv[n]];
        f[1] = m[q][t];
        f[2] = m[q][1 ^ m[b][t]];
        f[3] = 0;
    }
    poly = U(f[0]) | (U(f[1]) << 8) | (U(f[2]) << 16) | (U(f[3]) << 24);
    B r[33] = {1};
    for (int i = 0; i < 8; i++) {
        for (int u = 4 * i; u >= 0; u--) {
            auto y = m[r[u]];
            r[u] = y[f[0]];
            for (int v = 1; v <= 4; v++)
                r[u + v] ^= y[f[v]];
        }
        for (int v = 0; v < 4; v++)
            f[v] = s[f[v]];
    }
    U h = 0;
    for (int k = 31; k >= 0; k--) {
        check(r[k] < 2);
        h = 2 * h + r[k];
    }
    return h;
}
// The bottom two bits are determined by parity and the constant term.
struct Bitmap {
    std::vector<L> data = std::vector<L>(1U << 24);
    bool test(U h) const { return data[h >> 8] >> (h >> 2 & 63) & 1; }
    void mark(U h) { data[h >> 8] |= L(1) << (h >> 2 & 63); }
    long count() const {
        long n = 0;
        for (auto v : data)
            n += __builtin_popcountll(v);
        return n;
    }
};
std::vector<Equation> load(const char *path, U count) {
    std::vector<Equation> q(count);
    std::ifstream in(path, std::ios::binary);
    check(in.read((char *)q.data(), count * sizeof(Equation)) && in.peek() == EOF);
    return q;
}
template <class F> void each(U id, F fn) {
    B a = id >> 24, b = id >> 16, c = id >> 8, d = id;
    for (int j = 0; j < 128; j++) {
        B t = ts[b][j];
        if (a != 255 && !d) {
            if (m[c][t] == 1)
                for (int k = 0; k < 128; k++)
                    fn(j * 128 + k);
            continue;
        }
        B n = a == 255 ? (m[b][m[c][t]] ^ m[s[b]][d]) : m[1 ^ m[c][t]][inv[d]];
        B w = m[n][inv[s[t]]];
        if (tr[w])
            fn(j * 128 + wi[w]);
    }
}
void peel(const char *path, const char *output);
int main(int argc, char **argv) {
    bool tail = argc == 8 && std::string(argv[1]) == "--tail";
    if (tail)
        argv++;
    if (argc != 8 && argc != 9 && argc != 10 && argc != 11)
        return 2;
    for (int i = 0; i < 256; i++)
        for (int j = 0; j < 256; j++) {
            int v = 0;
            for (int k = 7; k >= 0; k--)
                v = (v << 1) ^ (v & 128 ? 0x11b : 0) ^ ((j >> k & 1) ? i : 0);
            m[i][j] = v;
            if (v == 1)
                inv[i] = j;
            if (i == j)
                s[i] = v;
        }

    int count = 0;
    for (int i = 0; i < 256; i++) {
        int v = i;
        for (int k = 0; k < 8; k++) {
            tr[i] ^= v;
            v = s[v];
        }
        if (tr[i]) {
            wi[i] = count;
            ws[count++] = i;
        }
    }
    check(count == 128);
    for (int b = 1; b < 256; b++) {
        int j = 0;
        for (int t = 1; t < 256; t++)
            if (tr[m[b][t]])
                ts[b][j++] = t;
        check(j == 128);
    }
    auto old = load(argv[1], 14671596), extra = load(argv[2], 1135615);
    // Each consecutive run is one orbit representative (pole,scale).
    std::vector<U> pairs, starts;
    for (int pass = 0; pass < 2; pass++) {
        auto &rows = pass ? extra : old;
        for (U j = 0; j < rows.size(); j++) {
            if (j)
                check(rows[j].id > rows[j - 1].id);
            U p = rows[j].id >> 16;
            if (!j || pairs.back() != p) {
                pairs.push_back(p);
                starts.push_back(j);
            }
        }
    }
    starts.push_back(extra.size());
    constexpr U M = 7650, K = 579, T = 16384;
    check(pairs.size() == M + K);
    std::vector<U> polys((M + K) * T), masks(polys.size());
    std::vector<B> occur(polys.size());
#pragma omp parallel for schedule(dynamic)
    for (U g = 0; g < M + K; g++) {
        B a = pairs[g] >> 8, b = pairs[g];
        for (int j = 0; j < 128; j++)
            for (int k = 0; k < 128; k++) {
                U i = g * T + j * 128 + k;
                masks[i] = norm(a, b, ts[b][j], ws[k], polys[i]);
            }
        auto &rows = g < M ? old : extra;
        for (U k = starts[g]; k < (g == M - 1 ? old.size() : starts[g + 1]); k++)
            each(rows[k].id, [&](U j) { occur[g * T + j] = 1; });
    }

    if (tail) {
        // Index the signed forest by increasing binary mask, as in trace.
        std::ifstream tags(argv[3], std::ios::binary), roots(argv[4], std::ios::binary);
        Bitmap valid;
        std::vector<U> offset(valid.data.size());
        U size = 0;
        for (U i = 0; i < offset.size(); i++) {
            B t[64];
            check(bool(tags.read((char *)t, 64)));
            offset[i] = size;
            for (int j = 0; j < 64; j++)
                if (t[j]) {
                    valid.data[i] |= L(1) << j;
                    size++;
                }
        }
        check(size == 134215680 && tags.peek() == EOF);
        std::vector<U> forest(size + 1), id(size + 1);
        check(roots.read((char *)forest.data(), 4 * forest.size()) && roots.peek() == EOF);
        U n = 0;
        for (U i = 1; i <= size; i++)
            if (forest[i] >> 1 == i)
                id[i] = ++n;
        auto index = [&](U h) {
            check(valid.test(h));
            L bit = L(1) << (h >> 2 & 63);
            return offset[h >> 8] + 1 + __builtin_popcountll(valid.data[h >> 8] & (bit - 1));
        };
        // Export one quartic representative per remaining binary label.
        // In the pole rows keep each occurrence, disregarding its sign.
        std::ofstream labels(argv[5], std::ios::binary), rows(argv[6], std::ios::binary);
        Bitmap emitted;
        U count = 0;
        for (U i = 0; i < masks.size(); i++) {
            U h = masks[i];
            U root = forest[index(h)] >> 1;
            check(root <= size && (!root || id[root]));
            if (root && !emitted.test(h)) {
                U record[] = {h, polys[i], id[root] - 1};
                labels.write((char *)record, sizeof record);
                emitted.mark(h);
                count++;
            }
            masks[i] = id[root];
        }
        check(count == std::count_if(forest.begin(), forest.end(), [](U x) { return x != 0; }));
        U total = 0;
        std::vector<U> list;
        for (U g = 0; g < M + K; g++) {
            auto &group = g < M ? old : extra;
            for (U j = starts[g]; j < (g == M - 1 ? old.size() : starts[g + 1]); j++) {
                list.clear();
                auto add = [&](U x) {
                    if (x)
                        list.push_back(x - 1);
                };
                each(group[j].id, [&](U k) { add(masks[g * T + k]); });
                for (U h : group[j].labels)
                    if (h)
                        add(id[forest[index(h)] >> 1]);
                U len = list.size();
                rows.write((char *)&len, 4);
                if (len)
                    rows.write((char *)list.data(), 4 * len);
                total += len;
            }
        }
        check(labels.flush() && rows.flush());
        std::cout << "free " << n << " labels " << count << " pole occurrences " << total
                  << std::endl;
        return 0;
    }
    Bitmap prior, covered, seen;
    for (auto &e : read_equations(argv[3]))
        for (auto h : e.labels)
            if (h)
                prior.mark(h);
    std::ifstream joint(argv[4]);
    std::string line;
    while (std::getline(joint, line)) {
        std::istringstream is(line);
        L v;
        is >> v >> v >> v;
        while (is >> v)
            prior.mark(v);
    }
    check(joint.eof());
    for (auto &e : old)
        for (U h : e.labels)
            if (h)
                prior.mark(h);
    if (argc == 11) {
        // A quartic with full-orbit cubic coefficient has a unique
        // conjugate in the class of the least coefficient in that orbit.
        std::array<std::vector<U>, 256> maps;
        for (U i = 0; i < masks.size(); i++) {
            U p = polys[i], a = p >> 24;
            if (s[s[s[s[a]]]] == a)
                continue;
            U t = a;
            for (int j = 1; j < 8; j++) {
                a = s[a];
                t = std::min(t, a);
            }
            while (p >> 24 != t)
                p = U(s[p & 255]) | U(s[(p >> 8) & 255]) << 8 | U(s[(p >> 16) & 255]) << 16 |
                    U(s[p >> 24]) << 24;
            if (maps[t].empty())
                maps[t].resize(1 << 24);
            U &v = maps[t][p & 0xffffff];
            check(!v || v == masks[i]);
            v = masks[i];
        }
        for (U t = 0; t < 256; t++)
            if (!maps[t].empty()) {
                const auto &v = maps[t];
                check(std::count(v.begin(), v.end(), 0) == (1 << 24) - (1 << 22));
                std::ofstream file(std::string(argv[10]) + std::to_string(t), std::ios::binary);
                check(bool(file.write((const char *)v.data(), v.size() * 4).flush()));
            }
    }
    if (argc >= 10) {
        // Code each orbit of the cubic coefficient by one plus its minimum.
        std::vector<B> trace(1 << 30);
        U countDistinct = 0;
        for (U i = 0; i < masks.size(); i++) {
            U t = polys[i] >> 24, u = t;
            for (int j = 0; j < 7; j++) {
                u = s[u];
                t = std::min(t, u);
            }
            auto &v = trace[masks[i] >> 2];
            if (!v) {
                countDistinct++;
                v = 1 + t;
            }
            check(v == 1 + t);
        }
        check(countDistinct == 134215680);
        std::ofstream f(argv[9], std::ios::binary);
        check(bool(f.write((char *)trace.data(), trace.size()).flush()));
    }
    for (U i = 0; i < M * T; i++)
        if (occur[i])
            prior.mark(masks[i]);
    covered = prior;
    for (auto &e : extra)
        for (U h : e.labels)
            if (h)
                covered.mark(h);
    for (U i = M * T; i < masks.size(); i++)
        if (occur[i])
            covered.mark(masks[i]);
    std::cout << "prior " << prior.count() << " total " << covered.count() << std::endl;
    std::ofstream out(argv[5]);
    std::ofstream block;
    if (argc >= 9)
        block.open(argv[8]);
    long miss = 0;
    for (U i = 0; i < masks.size(); i++) {
        U h = masks[i];
        if (argc >= 9 && !seen.test(h) && !prior.test(h))
            block << h << " " << polys[i] << "\n";
        if (!seen.test(h) && !covered.test(h)) {
            out << h << " " << polys[i] << "\n";
            miss++;
        }
        seen.mark(h);
    }
    std::cout << "seen " << seen.count() << " missing " << miss << std::endl;
    check(seen.count() == 134215680 && seen.count() == covered.count() + miss);
    check(bool(out.flush()));
    if (argc >= 9)
        check(bool(block.flush()));
    std::ofstream fresh(argv[6], std::ios::binary);
    for (U g = M; g < M + K; g++)
        for (U k = starts[g]; k < starts[g + 1]; k++) {
            std::vector<U> h;
            each(extra[k].id, [&](U j) {
                if (!prior.test(masks[g * T + j]))
                    h.push_back(masks[g * T + j]);
            });
            for (U v : extra[k].labels)
                if (v && !prior.test(v))
                    h.push_back(v);
            U n = h.size();
            fresh.write((char *)&n, 4);
            fresh.write((char *)h.data(), 4 * n);
        }
    check(bool(fresh.flush()));
    fresh.close();
    peel(argv[6], argv[7]);
}

// Only projected coordinates are eligible. Repeated occurrences within
// one row have a nonzero unit coefficient by the multiplicity bounds.
void peel(const char *path, const char *output) {
    struct Col {
        U count = 0, id = 0;
    };
    std::ifstream in(path, std::ios::binary);
    std::ofstream out(output, std::ios::binary);
    std::vector<U> offsets{0}, data;
    std::vector<L> bits(1 << 24);
    U n, empty = 0, duplicate = 0;
    while (in.read((char *)&n, 4)) {
        U line[131];
        check(n <= 131 && in.read((char *)line, 4 * n));
        std::sort(line, line + n);
        U r = std::unique(line, line + n) - line;
        if (!n)
            empty++;
        duplicate += n - r;
        for (U j = 0; j < r; j++) {
            U h = line[j];
            bits[h >> 8] |= L(1) << (h >> 2 & 63);
            data.push_back(h);
        }
        offsets.push_back(data.size());
    }
    U R = offsets.size() - 1;
    check(in.eof() && R == 1135615);
    std::vector<U> base(bits.size());
    U N = 0;
    for (U i = 0; i < bits.size(); i++) {
        base[i] = N;
        N += __builtin_popcountll(bits[i]);
    }
    check(N == 6418510);
    std::vector<Col> deg(N);
    std::vector<U> masks(N), order(R), pivot(N);
    for (U i = 0; i < R; i++)
        for (U j = offsets[i]; j < offsets[i + 1]; j++) {
            U h = data[j];
            U u = base[h >> 8] + __builtin_popcountll(bits[h >> 8] & ((L(1) << (h >> 2 & 63)) - 1));
            data[j] = u;
            masks[u] = h;
            deg[u].count++;
            deg[u].id ^= i;
        }
    std::vector<U> q;
    for (U u = 0; u < N; u++)
        if (deg[u].count == 1)
            q.push_back(u);
    std::cout << "empty " << empty << " duplicates " << duplicate << " queue " << q.size()
              << std::endl;
    U pos = 0, rank = 0, skip = 0, first = 0;
    for (U left = R; left;) {
        U i;
        if (pos < q.size()) {
            U u = q[pos++];
            if (!deg[u].count)
                continue;
            i = deg[u].id;
            check(!order[i] && deg[u].count == 1);
            order[i] = pivot[u] = ++rank;
            out.write((char *)&i, 4);
            out.write((char *)&masks[u], 4);
        } else {
            if (!skip)
                std::cout << "before discards " << rank << std::endl;
            while (order[first])
                first++;
            i = first;
            // Break a stall by dropping a row that exposes other rows.
            unsigned best = 0;
            for (U k = first; k < std::min(R, first + 32); k++)
                if (!order[k]) {
                    unsigned score = 0;
                    for (U j = offsets[k]; j < offsets[k + 1]; j++) {
                        U v = deg[data[j]].count;
                        score += v == 2 ? 32 : v == 3 ? 4 : v == 4;
                    }
                    if (score > best) {
                        i = k;
                        best = score;
                    }
                }
            skip++;
            order[i] = UINT32_MAX;
        }
        left--;
        for (U j = offsets[i]; j < offsets[i + 1]; j++) {
            U v = data[j];
            deg[v].id ^= i;
            if (--deg[v].count == 1)
                q.push_back(v);
        }
    }
    for (U i = 0; i < R; i++)
        if (order[i] != UINT32_MAX) {
            U c = 0;
            for (U j = offsets[i]; j < offsets[i + 1]; j++) {
                U k = pivot[data[j]];
                check(!k || k >= order[i]);
                c += k == order[i];
            }
            check(c == 1);
        }
    std::cout << "rank " << rank << " discarded " << skip << std::endl;
    check(bool(out.flush()));
}
