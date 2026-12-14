#include "q256_minimum_rows.hpp"
// g++ -O3 -march=native -std=c++17 -fopenmp scripts/check_1229_q256_peel.cpp -o peel
// Arguments: paired-equations cubic-equations joint product.txt seroussi.txt pivots [excluded]
#include <algorithm>
#include <array>
#include <deque>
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
int block[256];
// Normalize the quartic in Y=W+a by n=t^2*w, translate and take
// the product of its eight binary conjugates. Return the low 32 bits.
U norm(B a, B b, B t, B w) {
    B n = inv[m[s[t]][w]], j = m[t][n], k = m[1 ^ m[b][t]][n];
    B f[5] = {B(s[s[a]] ^ m[j][m[a][s[a]]] ^ m[k][s[a]] ^ m[s[b]][n]), m[j][s[a]], B(k ^ m[j][a]),
              j, 1};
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
constexpr U R = 14671596, N = 30 * 255 * 16384, OLD = 0xffffffff;
std::vector<Equation> rows(R);
std::vector<U> masks(N + 1), deg;
std::vector<B> used(R), target;
struct Item {
    U row, key;
};
std::deque<Item> todo[3];
void enqueue(U i, U x) { todo[__builtin_popcount(target[x])].push_back({i, x}); }
// At fixed (a,b), index the 128 choices of t and the 128 choices
// of w having absolute trace one after the indicated scalings.
template <class Fn> void each(const Equation &e, Fn fn) {
    B a = e.id >> 24, b = e.id >> 16, c = e.id >> 8, d = e.id;
    U base = 1 + (block[a] * 255 + b - 1) * 16384;
    for (int j = 0; j < 128; j++) {
        B t = ts[b][j], w = m[1 ^ m[c][t]][inv[m[d][s[t]]]];
        if (tr[w])
            fn(base + 128 * j + wi[w]);
    }
    for (U u : e.labels)
        if (u)
            fn(u);
}
// Arguments after --components are the paired rows, component roots,
// label table, exclusion table, block list, target output and forbidden bitmap.
int components(char **argv) {
    std::vector<U> root(134215681);
    std::ifstream input(argv[2], std::ios::binary);
    check(input.read((char *)root.data(), root.size() * 4) && input.peek() == EOF);
    std::vector<L> bits(1 << 24);
    std::vector<U> off(bits.size()), mask(root.size());
    std::ifstream table(argv[3], std::ios::binary);
    U index = 0, n = 0;
    std::vector<U> orig(1);
    for (U j = 0; j < bits.size(); j++) {
        B tags[64];
        check(bool(table.read((char *)tags, 64)));
        off[j] = index;
        for (U k = 0; k < 64; k++)
            if (tags[k]) {
                U hi = 64 * j + k;
                bits[j] |= L(1) << k;
                check(++index < root.size());
                if (root[index] >> 1 == index) {
                    n++;
                    mask[index] = n;
                    orig.push_back(hi * 4 + 3 - 2 * __builtin_parity(hi));
                }
            }
    }
    check(index == 134215680 && table.peek() == EOF);
    auto lookup = [&](U h) {
        L b = L(1) << (h >> 2 & 63), m = bits[h >> 8];
        check(m & b);
        U representative = root[off[h >> 8] + 1 + __builtin_popcountll(m & (b - 1))] >> 1;
        check(representative < mask.size() && (!representative || mask[representative]));
        return mask[representative];
    };
    for (U &h : masks)
        if (h)
            h = lookup(h);
    for (auto &e : rows)
        for (U &h : e.labels)
            if (h)
                h = lookup(h) + N + 1;

    std::vector<U> data, offset(1);
    data.reserve(140000000);
    deg.resize(n + 1);
    for (U i = 0; i < R; i++) {
        each(rows[i], [&](U u) {
            U v = u > N ? u - (N + 1) : masks[u];
            if (v) {
                deg[v]++;
                data.push_back(v);
            }
        });
        offset.push_back(data.size());
    }
    std::cout << "labels " << n << " occurrences " << data.size() << std::endl;
    std::vector<Equation>().swap(rows);
    std::vector<U>().swap(masks);
    using namespace std;

    FirstStall stall;
    U seen = 0;
    for (U x : deg)
        seen += x > 0;
    vector<U> order(n + 1);
    U got = 0;
    U r = minimum_rows(offset, data, deg, [&](U i, U x) { order[x] = ++got; }, &stall);
    cout << "present " << seen << " pivots " << r << " stall " << stall.pivots << " unresolved "
         << stall.columns << " in " << stall.rows << " rows" << endl;

    // All block labels outside the exclusion are untouched singleton
    // components. No such label can participate in a paired equation.
    ifstream tags(argv[4], ios::binary), blocklist(argv[5]);
    vector<B> flags(1u << 30);
    check(tags.read((char *)flags.data(), flags.size()) && tags.peek() == EOF);
    U h, p, keep = 0;
    while (blocklist >> h >> p)
        if (!flags[h >> 2]) {
            U j = lookup(h);
            check(j && orig[j] == h && !deg[j] && !order[j]);
            order[j] = ~0u;
            keep++;
        }
    check(blocklist.eof() && keep == 474995);
    ofstream targets(argv[6]);
    U extra = 0;
    for (U j = 1; j <= n; j++) {
        if (order[j] == ~0u || (order[j] && order[j] <= stall.pivots))
            continue;
        targets << orig[j] << "\n";
        extra++;
    }
    check(bool(targets.flush()));
    // Forbid every member of each unresolved component, including
    // block labels to be solved last. The target itself is allowed.
    U number = 0;
    for (U i = 0; i < flags.size(); i++) {
        flags[i] = 0;
        if (bits[i >> 6] >> (i & 63) & 1) {
            U j = lookup(i << 2);
            if (j && (!order[j] || order[j] > stall.pivots)) {
                flags[i] = 1;
                number++;
            }
        }
    }
    ofstream out(argv[7], ios::binary);
    check(bool(out.write((char *)flags.data(), flags.size()).flush()));
    cout << "extra " << extra << " blocked " << number << " block " << keep << endl;
    return 0;
}

int main(int argc, char **argv) {
    bool grouped = argc == 9 && std::string(argv[1]) == "--components";
    if (grouped) {
        argc--;
        argv++;
    }
    bool minimum = argc > 1 && std::string(argv[1]) == "--minimum";
    if (minimum) {
        argc--;
        argv++;
        check(argc == 8);
    }
    if (argc != 7 && argc != 8)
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
    std::vector<int> reps;
    int count = 0;
    for (int i = 0; i < 256; i++) {
        int v = i, low = i;
        for (int k = 0; k < 8; k++) {
            tr[i] ^= v;
            low = std::min(v, low);
            v = s[v];
        }
        if (tr[i]) {
            wi[i] = count;
            ws[count++] = i;
        }
        if (low == i && s[s[s[s[i]]]] != i) {
            block[i] = reps.size();
            reps.push_back(i);
        }
    }
    check(count == 128 && reps.size() == 30);
    for (int b = 1; b < 256; b++) {
        int j = 0;
        for (int t = 1; t < 256; t++)
            if (tr[m[b][t]])
                ts[b][j++] = t;
        check(j == 128);
    }
    std::ifstream in(argv[1], std::ios::binary);
    check(in.read((char *)rows.data(), R * sizeof(Equation)) && in.peek() == EOF);
#pragma omp parallel for schedule(static)
    for (int g = 0; g < 30 * 255; g++) {
        B a = reps[g / 255], b = g % 255 + 1;
        for (int j = 0; j < 128; j++)
            for (int k = 0; k < 128; k++)
                masks[1 + g * 16384 + j * 128 + k] = norm(a, b, ts[b][j], ws[k]);
    }
    if (grouped)
        return components(argv);
    // The missing two low bits are determined by irreducibility:
    // constant term one, and odd population including the leading bit.
    masks.reserve(135000000);
    std::vector<U> idx(1U << 30);
    for (U i = 1; i < masks.size(); i++) {
        auto &v = idx[masks[i] >> 2];
        check(!v);
        v = i;
    }
    U last = 0;
    for (auto &e : rows) {
        B a = e.id >> 24, b = e.id >> 16, c = e.id >> 8, d = e.id;
        check(e.id > last && reps[block[a]] == a && b && d && d != s[c]);
        last = e.id;
    }
    for (auto &e : rows)
        for (U &h : e.labels)
            if (h) {
                U &v = idx[h >> 2];
                if (!v) {
                    v = masks.size();
                    masks.push_back(h);
                }
                check(masks[v] == h);
                h = v;
            }
    std::cout << "available " << masks.size() - 1 << std::endl;
    deg.resize(masks.size());
    target.resize(masks.size());
    for (const auto &e : read_equations(argv[2]))
        for (U h : e.labels)
            if (h)
                deg[idx[h >> 2]] = OLD;
    std::ifstream more(argv[3]);
    std::string line;
    int old_count = 0;
    while (std::getline(more, line)) {
        std::istringstream is(line);
        L h;
        check(bool(is >> h >> h >> h));
        int n = 0;
        while (is >> h) {
            check(h >> 32 == 1);
            deg[idx[U(h) >> 2]] = OLD;
            n++;
        }
        check(is.eof() && n >= 1 && n <= 5);
        old_count++;
    }
    check(more.eof() &&
          (old_count == 106366 || old_count == 1032873 || (argc == 8 && old_count == 1106908)));
    for (int i = 4; i <= 5; i++) {
        std::ifstream input(argv[i]);
        L h;
        long w;
        while (input >> h >> w)
            target[idx[U(h) >> 2]] |= i - 3;
        check(input.eof());
    }
    std::vector<U>().swap(idx);

    if (argc == 8) {
        std::vector<B> tags(1u << 30);
        std::ifstream f(argv[7], std::ios::binary);
        check(bool(f.read((char *)tags.data(), tags.size())));
        for (U i = 1; i < masks.size(); i++)
            if (tags[masks[i] >> 2])
                deg[i] = OLD;
    }
    if (minimum) {
        // Renumber only columns present after excluding earlier systems.
        std::vector<U> labels(1), degrees(1), offset{0}, data;
        for (const auto &e : rows) {
            each(e, [&](U x) {
                U &v = deg[x];
                if (v == OLD)
                    return;
                if (!v) {
                    v = labels.size();
                    labels.push_back(masks[x]);
                    degrees.push_back(0);
                }
                degrees[v]++;
                data.push_back(v);
            });
            offset.push_back(data.size());
        }
        std::cout << "labels " << labels.size() - 1 << " occurrences " << data.size() << std::endl;
        std::vector<U>().swap(deg);
        std::vector<U>().swap(masks);
        std::vector<Equation>().swap(rows);
        std::ofstream out(argv[6], std::ios::binary);
        FirstStall stall;
        U rank = minimum_rows(
            offset, data, degrees,
            [&](U i, U v) { out.write((char *)&i, 4).write((char *)&labels[v], 4); }, &stall);
        std::cout << "first stall " << stall.pivots << " columns " << stall.columns << " rows "
                  << stall.rows << " occurrences " << stall.occurrences << std::endl;
        out.close();
        check(bool(out));
        std::cout << "pivots " << rank << std::endl;
        return 0;
    }
    // In deg, the high byte counts occurrences and the low 24 bits
    // hold the XOR of their row indices. OLD disables a coordinate.
    const U one = 1 << 24;
    L edges = 0;
    for (U i = 0; i < R; i++)
        each(rows[i], [&](U x) {
            edges++;
            U &d = deg[x];
            if (d != OLD) {
                check(d >> 24 < 254);
                d = (d ^ i) + one;
            }
        });
    long seen[4] = {}, all = 0;
    for (U x = 1; x < deg.size(); x++) {
        U v = deg[x];
        if (!v || v == OLD)
            continue;
        all++;
        seen[target[x]]++;
        if (v >> 24 == 1)
            enqueue(v ^ one, x);
    }
    std::cout << "edges " << edges << " new " << all << " targets " << seen[1] + seen[3] << " "
              << seen[2] + seen[3] << " " << all - seen[0] << " queue "
              << (todo[0].size() + todo[1].size() + todo[2].size()) << std::endl;
    std::ofstream out(argv[6], std::ios::binary);
    std::vector<U> order(R), pivot(R);
    U pivots = 0, discarded = 0, first = 0;
    long selected[4] = {};
    // Only the eligible labels affect stall scores. The interval moves
    // forward, so cache each row's filtered list for at most 64 slots.
    std::array<std::vector<U>, 64> window;
    U next = 0;
    for (;;) {
        int k = 2;
        while (k >= 0 && todo[k].empty())
            k--;
        U i;
        if (k < 0) {
            if (pivots + discarded == R)
                break;
            check(old_count == 1032873 || (argc == 8 && old_count == 1106908));
            if (!discarded)
                std::cout << "before stall " << pivots << std::endl;
            // Discarding a row exposes every label of degree two in it.
            // Score a short interval, breaking ties by earliest index.
            while (used[first])
                first++;
            for (next = std::max(first, next); next < std::min(first + 64, R); ++next) {
                auto &cached = window[next % 64];
                cached.clear();
                if (!used[next])
                    each(rows[next], [&](U x) {
                        if (deg[x] != OLD)
                            cached.push_back(x);
                    });
            }
            i = first;
            U best = 0;
            for (U j = first; j < std::min(first + 64, R); j++) {
                if (used[j])
                    continue;
                U score = 0;
                for (U x : window[j % 64]) {
                    U d = deg[x] >> 24;
                    score += 32 * (d == 2) + 4 * (d == 3) + (d == 4);
                }
                if (score > best) {
                    best = score;
                    i = j;
                }
            }
            discarded++;
        } else {
            auto item = todo[k].front();
            todo[k].pop_front();
            i = item.row;
            U key = item.key;
            if (used[i])
                continue;
            check(deg[key] == (one ^ i));
            U mask = masks[key];
            out.write((char *)&i, 4);
            out.write((char *)&mask, 4);
            selected[target[key]]++;
            pivot[i] = key;
            order[i] = ++pivots;
        }
        used[i] = 1;
        each(rows[i], [&](U x) {
            auto &v = deg[x];
            if (v == OLD)
                return;
            check(v >= one);
            v = (v ^ i) - one;
            if (v >> 24 == 1)
                enqueue(v ^ one, x);
        });
    }
    check(pivots + discarded == R && out.flush());
    if (discarded)
        std::cout << "discarded " << discarded << std::endl;
    std::cout << "pivots " << pivots << " targets " << selected[1] + selected[3] << " "
              << selected[2] + selected[3] << " " << pivots - selected[0] << std::endl;

    // Verify the triangular submatrix from scratch in original row
    // order. Every pivot occurs once in its row, and no previous pivot
    // occurs there. Use occurrence counts, even across the two sides.
    for (U i = 0; i < R; i++) {
        if (!order[i])
            continue;
        check(deg[pivot[i]] == 0);
        deg[pivot[i]] = order[i];
    }
    long on_source = 0;
#pragma omp parallel for reduction(+ : on_source)
    for (U i = 0; i < R; i++) {
        if (!order[i])
            continue;
        U count = 0;
        each(rows[i], [&](U x) {
            check(!deg[x] || deg[x] >= order[i]);
            if (x == pivot[i])
                count++;
        });
        check(count == 1);
        on_source += std::find(rows[i].labels, rows[i].labels + 3, pivot[i]) == rows[i].labels + 3;
    }
    std::cout << "source " << on_source << " compact " << pivots - on_source << "\n";
}
