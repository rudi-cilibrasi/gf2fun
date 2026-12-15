#include "q256_minimum_rows.hpp"
// g++ -O3 -std=c++17 -march=native check_1229_q256_trace.cpp -o trace
#include "q256_bulk_rows.hpp"
#include <array>
#include <iostream>
#include <sstream>
#include <algorithm>
using U = uint32_t;
using Row = std::array<U, 5>;
void check(bool ok) {
    if (!ok)
        throw std::runtime_error("input");
}
struct Forest {
    std::vector<int> par;
    std::vector<Row> pending;
    U rank = 0, fixed = 0;
    // Index just the valid binary masks. The low two bits are redundant.
    std::vector<uint64_t> bits;
    std::vector<U> offset;
    Forest(const std::vector<unsigned char> &tags) : bits(1 << 24), offset(1 << 24) {
        U n = 1;
        for (U i = 0; i < bits.size(); i++) {
            uint64_t b = 0;
            for (U j = 0; j < 64; j++)
                if (tags[i * 64 + j])
                    b |= uint64_t(1) << j;
            bits[i] = b;
            offset[i] = n;
            n += __builtin_popcountll(b);
        }
        check(n == 134215681);
        par.resize(n, -1);
    }
    U index(U h) const {
        uint64_t flag = uint64_t(1) << (h >> 2 & 63);
        U i = h >> 8;
        check(bits[i] & flag);
        return offset[i] + __builtin_popcountll(bits[i] & (flag - 1));
    }
    // Positive entries are twice the parent index plus a sign bit.
    // Negative entries store minus component size. Zero fixes a component.
    U find(U v) {
        int &p = par[v];
        if (p < 0)
            return v * 2;
        if (!p)
            return 0;
        U x = find(p >> 1);
        p = x ? (x ^ (p & 1)) : 0;
        return p;
    }
    // Treat earlier coordinates and the source trace classes as parameters.
    // Only the signed dependence on each free representative matters here.
    int collect(const Row &r, Row &id, int *c) {
        int n = 0;
        for (U h : r)
            if (h) {
                U x = find(index(h));
                if (!x)
                    continue;
                int i = 0;
                while (i < n && id[i] != (x >> 1))
                    ++i;
                if (i == n)
                    id[n++] = x >> 1;
                c[i] += (x & 1) ? -1 : 1;
            }
        int k = 0;
        for (int i = 0; i < n; ++i)
            if (c[i]) {
                c[k] = c[i];
                id[k++] = id[i];
            }
        return k;
    }
    bool impose(const Row &r) {
        Row id{};
        int c[5] = {};
        int k = collect(r, id, c);
        if (!k)
            return true;
        if (k > 2 || (k == 2 && std::abs(c[0]) != std::abs(c[1])))
            return false;
        ++rank;
        if (k == 1) {
            fixed -= par[id[0]];
            par[id[0]] = 0;
        } else {
            U a = id[0], b = id[1];
            if (par[a] > par[b])
                std::swap(a, b);
            par[a] += par[b];
            par[b] = 2 * a + (c[0] == c[1]);
        }
        return true;
    }
    // Freeze the substitutions before reusing the parent array. Each
    // surviving coefficient has magnitude at most five, hence is a unit.
    void peel() {
        for (auto &r : pending) {
            Row id{};
            int c[5] = {};
            int k = collect(r, id, c);
            check(k >= 2);
            std::fill(id.begin() + k, id.end(), 0);
            r = id;
        }
        std::fill(par.begin(), par.end(), 0);
        for (const auto &r : pending)
            for (U v : r)
                if (v)
                    ++par[v];
        U before = rank;
        for (;;) {
            size_t i = 0;
            for (const auto &r : pending) {
                if (std::none_of(r.begin(), r.end(), [&](U v) { return par[v] == 1; })) {
                    pending[i++] = r;
                    continue;
                }
                ++rank;
                for (U v : r)
                    if (v)
                        check(--par[v] >= 0);
            }
            if (i == pending.size())
                break;
            pending.resize(i);
        }
        std::cout << "peeled " << rank - before << " unresolved rows " << pending.size()
                  << std::endl;
    }
    // After singleton removal stalls, discard rows until it can resume.
    // Reuse the degree array and keep the XOR of the live incident rows.
    void finish() {
        if (pending.empty())
            return;
        std::vector<U> ids(par.size()), queue;
        std::vector<bool> removed(pending.size());
        for (U i = 0; i < pending.size(); ++i)
            for (U v : pending[i])
                if (v) {
                    check(par[v] >= 2);
                    ids[v] ^= i;
                }
        U before = rank, dropped = 0, first = 0, head = 0;
        for (U left = pending.size(); left; --left) {
            while (head < queue.size() && !par[queue[head]])
                ++head;
            U i;
            if (head < queue.size()) {
                U v = queue[head++];
                i = ids[v];
                check(par[v] == 1 && !removed[i] &&
                      std::count(pending[i].begin(), pending[i].end(), v) == 1);
                ++rank;
            } else {
                while (removed[first])
                    ++first;
                i = first;
                U best = 0;
                for (U j = first; j < std::min<U>(first + 64, pending.size()); ++j) {
                    if (removed[j])
                        continue;
                    U score = 0;
                    for (U v : pending[j]) {
                        int k = par[v];
                        score += 32 * (k == 2) + 4 * (k == 3) + (k == 4);
                    }
                    if (score > best) {
                        best = score;
                        i = j;
                    }
                }
                ++dropped;
            }
            removed[i] = true;
            for (U v : pending[i])
                if (v) {
                    ids[v] ^= i;
                    check(--par[v] >= 0);
                    if (par[v] == 1)
                        queue.push_back(v);
                }
        }
        std::cout << "rescued " << rank - before << " discarded " << dropped << std::endl;
    }
    void add(const Row &r) {
        if (!impose(r))
            pending.push_back(r);
    }
    void close() {
        for (;;) {
            U old = rank;
            size_t i = 0;
            for (const auto &r : pending)
                if (!impose(r))
                    pending[i++] = r;
            pending.resize(i);
            std::cout << "rank " << rank << " fixed " << fixed << " pending " << i << std::endl;
            if (old == rank)
                break;
        }
    }
};
// Before fixing the new class, project onto its free source components.
// In mixed mode the compact side can involve these parameters too.
// A single occurrence gives a unit even when it carries weight 256.
U recover(bool minimum, bool mixed, bool scored, Forest &g, U a, const std::string &prefix,
          const std::string &hits, const char *compact) {
    using namespace std;
    vector<U> map(1 << 24), keys;
    ifstream file(prefix + to_string(a), ios::binary);
    check(file.read((char *)map.data(), 4 * map.size()) && file.peek() == EOF);
    for (U &h : map)
        if (h) {
            h = g.find(g.index(h)) >> 1;
            if (h)
                keys.push_back(h);
        }
    sort(keys.begin(), keys.end());
    keys.erase(unique(keys.begin(), keys.end()), keys.end());
    for (U &h : map)
        if (h)
            h = 1 + (lower_bound(keys.begin(), keys.end(), h) - keys.begin());
    U n = keys.size();
    unsigned char M[256][256];
    for (int i = 0; i < 256; i++)
        for (int j = 0; j < 256; j++) {
            int v = 0;
            for (int k = 7; k >= 0; k--)
                v = (v << 1) ^ (v & 128 ? 283 : 0) ^ ((j >> k & 1) ? i : 0);
            M[i][j] = v;
        }
    vector<U> deg(n + 1), ids(n + 1), rows, offset{0};
    ifstream hit(hits, ios::binary), in(compact, ios::binary);
    Row r;
    U extra = 0;
    while (in.read((char *)&r, sizeof r)) {
        U p, b;
        check(bool(hit.read((char *)&p, 4).read((char *)&b, 4)));
        check((p >> 16) == (a << 8) && b < 65536);
        bool known = true;
        Row labels{};
        U size = 0;
        for (U h : r)
            if (h) {
                U v = g.find(g.index(h)) >> 1;
                if (!v)
                    continue;
                if (!mixed) {
                    known = false;
                    break;
                }
                auto it = lower_bound(keys.begin(), keys.end(), v);
                if (it == keys.end() || *it != v) {
                    known = false;
                    break;
                }
                labels[size++] = 1 + (it - keys.begin());
            }
        if (!known)
            continue;
        if (size)
            extra++;
        // Compact occurrences in reverse order, followed by the source.
        while (size) {
            U x = labels[--size];
            deg[x]++;
            ids[x] ^= offset.size() - 1;
            rows.push_back(x);
        }
        // In U+kV the top byte stays a. The quadratic coefficient
        // is k, the two low bytes are translated by k times V's.
        for (U k = 0; k < 256; k++) {
            U x = map[(p & 65535) ^ (k << 16) ^ (U(M[b >> 8][k]) << 8) ^ M[b & 255][k]];
            if (x) {
                deg[x]++;
                ids[x] ^= offset.size() - 1;
                rows.push_back(x);
            }
        }
        check(rows.size() < UINT32_MAX);
        offset.push_back(rows.size());
    }
    check(in.eof() && !in.gcount() && hit.peek() == EOF);
    if (mixed)
        cout << "added " << a << " rows " << extra << " occurrences " << rows.size() << endl;
    U count = offset.size() - 1;
    U forward =
        minimum ? minimum_rows(offset, rows, deg, [](U, U) {}, nullptr, scored ? 32 : 0) : 0;
    vector<U> queue, order(count), pivot(n + 1);
    for (U v = 1; v <= n; v++)
        if (deg[v] == 1)
            queue.push_back(v);
    U head = 0, rank = 0, first = 0;
    for (U left = count; left; left--) {
        while (head < queue.size() && !deg[queue[head]])
            head++;
        U i;
        if (head < queue.size()) {
            U v = queue[head++];
            i = ids[v];
            check(deg[v] == 1 && !order[i]);
            pivot[v] = order[i] = ++rank;
        } else {
            while (order[first])
                first++;
            i = first;
            U best = 0;
            for (U j = i; j < min<U>(first + 16, count); j++)
                if (!order[j]) {
                    U s = 0;
                    for (U r = offset[j]; r < offset[j + 1]; r++) {
                        U d = deg[rows[r]];
                        s += 32 * (d == 2) + 4 * (d == 3) + (d == 4);
                    }
                    if (s > best) {
                        best = s;
                        i = j;
                    }
                }
            order[i] = ~0u;
        }
        for (U r = offset[i]; r < offset[i + 1]; r++) {
            U v = rows[r];
            ids[v] ^= i;
            if (--deg[v] == 1)
                queue.push_back(v);
        }
    }
    for (U i = 0; i < count; i++)
        if (order[i] != ~0u) {
            U occ = 0;
            for (U r = offset[i]; r < offset[i + 1]; r++) {
                U x = pivot[rows[r]];
                check(!x || x >= order[i]);
                occ += x == order[i];
            }
            check(occ == 1);
        }

    if (minimum)
        cout << "forward " << a << " rank " << forward << " reverse " << rank << endl;
    rank = max(rank, forward);
    cout << "source class " << a << " usable " << count << " recovered " << rank << endl;
    return rank;
}
int main(int argc, char **argv) {
    std::string maps, hits;
    std::string roots, residual;
    if (argc > 2 && std::string(argv[1]) == "--residual") {
        residual = argv[2];
        argv += 2;
        argc -= 2;
    }
    if (argc > 2 && std::string(argv[1]) == "--components") {
        roots = argv[2];
        argv += 2;
        argc -= 2;
    }
    check(residual.empty() || !roots.empty());
    bool scored = argc > 1 && std::string(argv[1]) == "--scored";
    bool mixed = scored || (argc > 1 && std::string(argv[1]) == "--mixed");
    if (mixed) {
        argv++;
        argc--;
    }
    bool minimum = argc > 1 && std::string(argv[1]) == "--minimum";
    if (minimum) {
        argc--;
        argv++;
        check(argc > 3 && std::string(argv[1]) == "--recover");
    }
    check(!mixed || minimum);
    U recovered = 0;
    if (argc > 3 && std::string(argv[1]) == "--recover") {
        maps = argv[2];
        hits = argv[3];
        argc -= 3;
        argv += 3;
        check(argc > 1 && std::string(argv[1]) == "--ordered");
    }
    bool ordered = argc > 1 && std::string(argv[1]) == "--ordered";
    check(roots.empty() || ordered);
    if (ordered) {
        argc--;
        argv++;
    }
    check(argc >= 7 && argc <= 26);
    std::vector<Row> base;
    for (auto &e : read_equations(argv[1]))
        base.push_back({e.labels[0], e.labels[1], e.labels[2]});
    std::ifstream f(argv[2]);
    std::string line;
    while (std::getline(f, line)) {
        std::istringstream s(line);
        uint64_t x;
        check(bool(s >> x >> x >> x));
        Row r{};
        U i = 0;
        while (s >> x) {
            check(i < 5 && (x >> 32) == 1);
            r[i++] = x;
        }
        check(i && s.eof());
        base.push_back(r);
    }
    check(f.eof() && base.size() == 14657313);

    std::vector<unsigned char> tags(1u << 30);
    std::ifstream table(argv[3], std::ios::binary);
    check(bool(table.read((char *)tags.data(), tags.size())));
    Forest g(tags);
    int cores[] = {32, 33, 34, 35, 36, 37, 38, 39, 46, 47, 48, 49, 50, 51, 110, 111, 3, 6, 7, 8};
    bool used[256] = {};
    for (int i = 6; i < argc; i++)
        used[cores[i - 6] + 1] = true;
    // Tags 1 and 2 exclude old equations and compact hits. Keep the
    // codes of reserved classes distinct until we reach their source rows.
    for (auto &v : tags)
        v = used[v] ? (ordered ? v : 1) : 0;
    // Use tag 3 for a non-reserved old label during joint reduction.
    for (auto &r : base) {
        if (ordered)
            g.add(r);
        for (U h : r)
            if (h) {
                auto &v = tags[h >> 2];
                if (!ordered)
                    v = 1;
                else if (!v)
                    v = 3;
            }
    }
    if (ordered)
        g.close();
    std::vector<Row>().swap(base);

    for (int i = 6; i < argc; i++) {
        if (ordered) {
            // Fix one arbitrary parameter for each free component meeting
            // the new source class. All other labels in it are now known.
            unsigned code = cores[i - 6] + 1;
            if (!maps.empty())
                recovered += recover(minimum, mixed, scored, g, code - 1, maps,
                                     hits + std::to_string(i - 6), argv[i]);
            U parameters = 0, saved = 0;
            for (U j = 0; j < tags.size(); ++j) {
                if (tags[j] != code)
                    continue;
                tags[j] = 1;
                U x = g.find(g.index(j << 2));
                if (x) {
                    ++parameters;
                    g.par[x >> 1] = 0;
                } else {
                    ++saved;
                }
            }
            std::cout << "class " << code - 1 << " parameters " << parameters << " saved " << saved
                      << std::endl;
        }
        std::ifstream rows(argv[i], std::ios::binary);
        Row r;
        while (rows.read((char *)&r, sizeof r)) {
            for (auto &h : r)
                if (h) {
                    auto &v = tags[h >> 2];
                    if (v == 1)
                        h = 0;
                    else if (!v)
                        v = 2;
                }
            g.add(r);
        }
        check(rows.eof() && !rows.gcount());
        std::cout << argv[i] << std::endl;
        g.close();
    }
    if (!roots.empty()) {
        // Before the pending-row peel, keep the signed components intact.
        std::vector<U> values(g.par.size());
        U free = 0, nonzero = 0;
        for (U i = 1; i < values.size(); i++) {
            U v = g.find(i);
            values[i] = v;
            nonzero += v != 0;
            free += (v >> 1) == i;
        }
        if (!residual.empty()) {
            // Number the surviving roots in mask order, starting at zero.
            std::vector<U> number(values.size());
            U next = 0;
            for (U i = 1; i < values.size(); ++i)
                if ((values[i] >> 1) == i)
                    number[i] = next++;
            check(next == free);
            std::ofstream pending(residual, std::ios::binary);
            for (const Row &r : g.pending) {
                Row id{};
                int c[5] = {};
                U k = g.collect(r, id, c);
                check(2 <= k && k <= id.size());
                for (U j = 0; j < k; ++j) {
                    check(c[j] && std::abs(c[j]) <= 5 && (values[id[j]] >> 1) == id[j]);
                    id[j] = number[id[j]];
                }
                pending.write((char *)&k, sizeof k);
                pending.write((char *)id.data(), k * sizeof(U));
            }
            check(bool(pending.flush()));
        }
        std::ofstream out(roots, std::ios::binary);
        check(bool(out.write((char *)values.data(), values.size() * 4).flush()));
        std::cout << "free " << free << " nonzero " << nonzero << std::endl;
    } else {
        g.peel();
        if (ordered)
            g.finish();
    }
    if (ordered) {
        // Restore the same exclusion table as in separate reduction.
        for (auto &v : tags)
            if (v == 3)
                v = 1;
    }
    std::ifstream block(argv[4]);
    U h, p, n = 0, keep = 0;
    while (block >> h >> p) {
        n++;
        keep += !tags[h >> 2];
    }
    check(n == 6461648 && block.eof());
    if (!maps.empty())
        std::cout << "recovered total " << recovered << std::endl;
    std::cout << "remaining block " << keep << " other total "
              << keep + (ordered ? 0 : 14090206) + g.rank + recovered << std::endl;
    std::ofstream out(argv[5], std::ios::binary);
    check(bool(out.write((char *)tags.data(), tags.size()).flush()));
}
