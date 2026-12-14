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
int main(int argc, char **argv) {
    check(argc >= 7 && argc <= 22);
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
    int cores[] = {32, 33, 34, 35, 36, 37, 38, 39, 46, 47, 48, 49, 50, 51, 110, 111};
    bool used[256] = {};
    for (int i = 6; i < argc; i++)
        used[cores[i - 6] + 1] = true;
    for (auto &v : tags)
        v = used[v];
    for (auto &r : base)
        for (U h : r)
            if (h)
                tags[h >> 2] = 1;

    for (int i = 6; i < argc; i++) {
        std::ifstream rows(argv[i], std::ios::binary);
        Row r;
        while (rows.read((char *)&r, sizeof r)) {
            for (auto &h : r)
                if (h) {
                    auto &v = tags[h >> 2];
                    if (v == 1)
                        h = 0;
                    else
                        v = 2;
                }
            g.add(r);
        }
        check(rows.eof() && !rows.gcount());
        std::cout << argv[i] << std::endl;
        g.close();
    }
    g.peel();
    std::ifstream block(argv[4]);
    U h, p, n = 0, keep = 0;
    while (block >> h >> p) {
        n++;
        keep += !tags[h >> 2];
    }
    check(n == 6461648 && block.eof());
    std::cout << "remaining block " << keep << " other total " << keep + 14090206 + g.rank
              << std::endl;
    std::ofstream out(argv[5], std::ios::binary);
    check(bool(out.write((char *)tags.data(), tags.size()).flush()));
}
