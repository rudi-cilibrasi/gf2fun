// g++ -std=c++17 -O3 -mavx2 -mgfni -fopenmp scripts/check_1229_q256_block.cpp -o block
// Verify the projected supports and eliminate singleton rows.
#include "q256_quartic_arithmetic.hpp"
#include <cstring>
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
            if (t == 1)
                inv[i] = j;
        }
}
template <int D> inline void reduce_compact(V *t, const V *m) {
    for (int j = 2 * D - 2; j >= D; --j)
        for (int k = 0; k < D; k++)
            t[j - D + k] ^= times(t[j], m[k]);
}
using L = uint64_t;
void check(bool ok, const char *msg = "invalid quartic certificate") {
    if (!ok)
        throw std::runtime_error(msg);
}
// A packed membership map plus rank within that map maps either
// a binary norm or a conjugate quartic to its column number.
struct Lookup {
    std::vector<L> bits;
    std::vector<U> off, ids;
    Lookup(int n) : bits(1 << n), off(1 << n) {}
    void mark(U v) { bits[v >> 6] |= L(1) << (v % 64); }
    U rank(U v) const {
        return off[v >> 6] + __builtin_popcountll(bits[v >> 6] & ((L(1) << (v % 64)) - 1));
    }
    void build(U n) {
        U sum = 0;
        for (U i = 0; i < bits.size(); i++) {
            off[i] = sum;
            sum += __builtin_popcountll(bits[i]);
        }
        check(n == sum);
        ids.resize(n);
    }
    U find(U v) const { return (bits[v >> 6] >> (v % 64) & 1) ? ids[rank(v)] : ~0U; }
};
struct Row {
    U h, p, c;
};
U square(U p) {
    U r = 0;
    for (int i = 0; i < 32; i += 8) {
        Byte k = p >> i;
        r |= U(mul[k][k]) << i;
    }
    return r;
}
template <int D>
void project(const Row *a, U n, std::vector<U> *out, const Lookup &bin, const Lookup &ext,
             std::array<U, 5> *compact = nullptr, bool shift = false) {
    static_assert(D == 20 || D == 21);
    alignas(32) Byte packed[6][32] = {};
    for (U j = 0; j < n; j++) {
        for (U i = 0; i < 4; i++)
            packed[i][j] = a[j].p >> (8 * i);
        for (U i = 0; i < 2; i++)
            packed[4 + i][j] = a[j].c >> (8 * i);
    }
    V z[6];
    std::memcpy(z, packed, sizeof(z));
    V u[] = {z[0], z[1], z[2], z[3], rep(1)},
      v[] = {z[4], z[5], rep(D == 20 || shift), rep(D == 21), rep(0)}, m[D + 1] = {};
    for (int i = 0; i < D - 17; i++)
        for (int j = i + 1; j <= 4; j++) {
            V x = times(u[i], v[j]) ^ times(u[j], v[i]);
            for (int k = 0; k <= D; k++)
                if (basis[i][j] >> k & 1)
                    m[k] ^= x;
        }
    // Track powers at 16 for quartic extraction and at 24 and 32 for smoothness.
    V r[D] = {}, s16[D], s24[D];
    r[16] = rep(1);
    for (int k = 5; k <= 32; k++) {
        V t[2 * D - 1] = {};
        for (int i = 0; i < D; i++)
            t[2 * i] = times(r[i], r[i]);
        reduce_compact<D>(t, m);
        std::copy(t, t + D, r);
        if (k == 16)
            std::copy(r, r + D, s16);
        if (k == 24)
            std::copy(r, r + D, s24);
    }
    r[1] ^= rep(1);
    s16[1] ^= rep(1);
    s24[1] ^= rep(1);
    V t[2 * D - 1] = {}, bad = {};
    for (int i = 0; i < D; i++)
        for (int j = 0; j < D; j++)
            t[i + j] ^= times(r[i], s24[j]);
    reduce_compact<D>(t, m);
    for (int i = 0; i < D; i++)
        bad |= t[i];
    U pass = _mm256_movemask_epi8(_mm256_cmpeq_epi8(bad, rep(0)));
    for (U j = 0; j < n; j++) {
        check(a[j].c < 65536);
        check(pass >> j & 1, "unsupported compact polynomial");
        Poly f = {}, g = {}, h = {};
        for (int i = 0; i <= D; i++) {
            f[i] = ((Byte *)(m + i))[j];
            if (i < D) {
                g[i] = ((Byte *)(r + i))[j];
                h[i] = ((Byte *)(s16 + i))[j];
            }
        }
        check(f[D] == 1);
        // Strip linear and quadratic factors from the degree-dividing-four part.
        auto q = gcd(f, g), sm = gcd(q, h);
        int d = degree(q) - degree(sm);
        check(d % 4 == 0);
        if (compact) {
            if (d)
                separate(quotient(q, sm), compact[j].data());
            continue;
        }
        auto &row = out[j];
        row.reserve(6);
        if (d) {
            U labels[5];
            separate(quotient(q, sm), labels);
            for (int i = 0; i < d / 4; i++) {
                U k = bin.find(labels[i] >> 2);
                if (k != ~0U)
                    row.push_back(k);
            }
        }
        // All degree-four source factors occur in the finite pencil.
        Byte e = a[j].c >> 8, b = a[j].c;
        for (U k = 0; k < 256; k++) {
            U p = a[j].p ^ (k << (8 * (D - 18))) ^ (U(mul[e][k]) << 8) ^ mul[b][k];
            U id = ext.find(p);
            if (id != ~0U)
                row.push_back(id);
        }
        std::sort(row.begin(), row.end());
        row.erase(std::unique(row.begin(), row.end()), row.end());
        check(std::binary_search(row.begin(), row.end(), bin.find(a[j].h >> 2)));
    }
}

constexpr U columns = 6461648;
struct System {
    // Each row stores its live column count and the XOR of live indices.
    // Its last index is thus available without rescanning the row.
    struct State {
        U count, id;
    };
    std::vector<State> rows;
    std::vector<U> incidence, queue;
    U columns;
    std::vector<U> start;
    std::vector<bool> known;
    explicit System(U n = ::columns) : columns(n), start(n + 1), known(n) {}

    void add(const std::vector<U> &v) {
        U id = 0, n = 0;
        for (U j : v) {
            id ^= j;
            n++;
            incidence.push_back(j);
            ++start[j + 1];
        }
        if (n == 1)
            queue.push_back(rows.size());
        rows.push_back({n, id});
    }

    U solve(bool complete = true) {
        for (U i = 0; i < columns; i++)
            start[i + 1] += start[i];
        std::vector<U> next = start, adj(incidence.size());
        U pos = 0;
        for (U i = 0; i < rows.size(); i++)
            for (U j = 0; j < rows[i].count; j++)
                adj[next[incidence[pos++]]++] = i;
        check(pos == incidence.size());
        std::vector<U>().swap(incidence);
        U pivots = 0;
        for (U i = 0; i < queue.size(); i++) {
            auto row = rows[queue[i]];
            if (!row.count)
                continue;
            U j = row.id;
            check(row.count == 1 && j < columns && !known[j]);
            known[j] = true;
            pivots++;
            for (U k = start[j]; k < start[j + 1]; k++) {
                auto &other = rows[adj[k]];
                check(other.count > 0);
                other.id ^= j;
                if (--other.count == 1)
                    queue.push_back(adj[k]);
            }
        }
        if (complete)
            check(std::all_of(known.begin(), known.end(), [](bool x) { return x; }),
                  "unresolved dependency cycle");
        return pivots;
    }
};

template <int D>
void pencils(const std::vector<Row> &rows, const Lookup &bin, const Lookup &ext, System &system,
             std::ofstream &samples) {
    for (U i = 0; i < rows.size(); i += 65536) {
        U n = std::min<U>(65536, rows.size() - i);
        std::vector<std::vector<U>> projected(n);
#pragma omp parallel for schedule(dynamic, 16)
        for (U j = 0; j < n; j += 32)
            project<D>(rows.data() + i + j, std::min<U>(32, n - j), projected.data() + j, bin, ext);
        for (U j = 0; j < n; j++) {
            if ((i + j) % ((rows.size() + 15) / 16) == 0) {
                const auto &a = rows[i + j];
                samples << D << " " << a.h << " " << a.p << " " << a.c;
                for (auto k : projected[j])
                    samples << " " << k;
                samples << "\n";
            }
            system.add(projected[j]);
        }
    }
}

// The trace calculation needs only the compact quartics. All source
// quartics lie in the class determined by the leading two coefficients.
int trace_rows(const char *input, const char *output, U coefficient) {
    std::ifstream in(input, std::ios::binary);
    std::vector<Row> rows;
    U p, c;
    check(coefficient < 256);
    while (in.read((char *)&p, 4)) {
        check(bool(in.read((char *)&c, 4)));
        check((p >> 16) == (coefficient << 8) && c < 65536);
        rows.push_back({0, p, c});
    }
    check(in.eof() && !in.gcount() && !rows.empty());
    std::vector<std::array<U, 5>> result(rows.size());
    Lookup unused(0);
#pragma omp parallel for schedule(dynamic, 128)
    for (size_t i = 0; i < rows.size(); i += 32)
        project<20>(rows.data() + i, std::min<size_t>(32, rows.size() - i), nullptr, unused, unused,
                    result.data() + i);
    std::ofstream out(output, std::ios::binary);
    check(bool(out.write((char *)result.data(), result.size() * 20).flush()));
    return 0;
}

#include "q256_smooth_batch.hpp"

// Try all depressed cubic denominators in byte order for this numerator.
// Keep the first pencil with one unresolved occurrence, namely the target.
U isolate(U column, U p, const Lookup &bin, const Lookup &ext, const std::vector<bool> &known) {
    for (U start = 0; start < 65536; start += 32) {
        U pass = batch<21>(p, start);
        while (pass) {
            U c = start + __builtin_ctz(pass);
            pass &= pass - 1;
            U count = 0, last = ~0u;
            auto mark = [&](U v) {
                if (v != ~0u && !known[v]) {
                    count++;
                    last = v;
                }
            };
            for (U k = 0; k < 256 && count < 2; k++) {
                U t = p ^ (k << 24) ^ (U(mul[c >> 8][k]) << 8) ^ mul[c & 255][k];
                mark(ext.find(t));
            }
            if (count != 1 || last != column)
                continue;
            Row a{0, p, c};
            std::array<U, 5> compact{};
            project<21>(&a, 1, nullptr, bin, ext, &compact);
            for (U h : compact)
                if (h)
                    mark(bin.find(h >> 2));
            if (count == 1)
                return c;
        }
    }
    return 65536;
}

// --tail labels pole-rows hit-files...
// --seed labels pole-rows hit-files... supplied-bitmap
// Insert --shift before streams with denominator T^3 + T^2 + eT + f.
// The final isolation search still uses T^3 + eT + f.
// Repetitions must survive projection onto signed components. Only use
// a row when one occurrence remains, so its coefficient is still a unit.
int tail(int argc, char **argv) {
    using namespace std;
    ifstream file(argv[2], ios::binary | ios::ate);
    check(bool(file));
    size_t size = file.tellg();
    check(size && size % sizeof(Row) == 0);
    vector<Row> labels(size / sizeof(Row));
    file.seekg(0);
    check(bool(file.read((char *)labels.data(), size)));
    Lookup bin(24), ext(26);
    U n = 0;
    for (auto r : labels) {
        check(r.c < labels.size());
        n = max(n, r.c + 1);
        bin.mark(r.h >> 2);
        for (int i = 0; i < 8; i++) {
            ext.mark(r.p);
            r.p = square(r.p);
        }
    }
    bin.build(labels.size());
    ext.build(8 * labels.size());
    for (auto r : labels) {
        bin.ids[bin.rank(r.h >> 2)] = r.c;
        for (int i = 0; i < 8; i++) {
            ext.ids[ext.rank(r.p)] = r.c;
            r.p = square(r.p);
        }
    }
    vector<U> choice(n, ~0u);
    for (auto r : labels)
        choice[r.c] = min(choice[r.c], r.p);
    vector<Row>().swap(labels);
    System system(n);
    ifstream poles(argv[3], ios::binary);
    vector<U> row;
    for (U i = 0; i < 14671596 + 1135615; i++) {
        U len;
        check(poles.read((char *)&len, 4) && len <= 131);
        row.resize(len);
        if (len)
            check(bool(poles.read((char *)row.data(), 4 * len)));
        for (U v : row)
            check(v < n);
        system.add(row);
    }
    check(poles.peek() == EOF);
    cout << "columns " << n << " poles " << system.incidence.size() << endl;
    const bool seeded = std::string(argv[1]) == "--seed";
    bool shift = false;
    for (int j = 4; j < argc - seeded; j++) {
        if (std::string(argv[j]) == "--residual") {
            check(j == 4 && j + 1 < argc - seeded);
            std::ifstream pending(argv[++j], std::ios::binary);
            check(bool(pending));
            U len, count = 0;
            while (pending.read((char *)&len, sizeof len)) {
                check(2 <= len && len <= 5);
                row.resize(len);
                check(bool(pending.read((char *)row.data(), len * sizeof(U))));
                for (U column : row)
                    check(column < n);
                system.add(row);
                ++count;
            }
            check(pending.eof() && pending.gcount() == 0);
            cout << "residual " << count << " cumulative " << system.incidence.size() << endl;
            continue;
        }
        if (std::string(argv[j]) == "--shift") {
            check(!shift && j + 1 < argc - seeded);
            shift = true;
            continue;
        }
        ifstream hits(argv[j], ios::binary);
        check(bool(hits));
        U count = 0;
        for (;;) {
            constexpr U batch = 65536;
            vector<array<U, 2>> data(batch);
            hits.read((char *)data.data(), 8 * batch);
            check(hits.gcount() % 8 == 0);
            U len = hits.gcount() / 8;
            if (!len)
                break;
            count += len;
            vector<Row> a(len);
            for (U i = 0; i < len; i++)
                a[i] = {0, data[i][0], data[i][1]};
            vector<array<U, 5>> compact(len);
#pragma omp parallel for schedule(dynamic, 128)
            for (U i = 0; i < len; i += 32)
                project<21>(a.data() + i, min(32u, len - i), nullptr, bin, ext,
                            compact.data() + i, shift);
            for (U i = 0; i < len; i++) {
                row.clear();
                auto add = [&](U v) {
                    if (v != ~0u)
                        row.push_back(v);
                };
                for (U h : compact[i])
                    if (h)
                        add(bin.find(h >> 2));
                U c = a[i].c;
                for (U k = 0; k < 256; k++) {
                    U p = a[i].p ^ (k << 24) ^ (shift ? k << 16 : 0) ^
                          (U(mul[c >> 8][k]) << 8) ^ mul[c & 255][k];
                    add(ext.find(p));
                }
                system.add(row);
            }
        }
        check(hits.eof() && count);
        cout << "cubic " << count << " cumulative " << system.incidence.size() << endl;
    }
    U inputs = 0;
    if (seeded) {
        std::ifstream in(argv[argc - 1], std::ios::binary);
        check(bool(in));
        // One bit for each supplied column, low bit first.
        for (U i = 0; i < n; i += 8) {
            int bits = in.get();
            check(bits >= 0);
            for (U j = 0; j < 8; j++)
                if (bits >> j & 1) {
                    check(i + j < n);
                    system.add({i + j});
                    inputs++;
                }
        }
        check(in.peek() == EOF);
        cout << "supplied " << inputs << endl;
    }
    U count = system.solve(false);
    cout << "pivots " << count << " remaining " << n - count << endl;
    U found = 0;
    uint64_t sum = 0;
#pragma omp parallel for schedule(dynamic, 256) reduction(+ : found, sum)
    for (U i = 0; i < n; i++)
        if (!system.known[i]) {
            check(choice[i] != ~0u && ext.find(choice[i]) == i);
            U c = isolate(i, choice[i], bin, ext, system.known);
            if (c < 65536) {
                found++;
                sum += c;
            }
        }
    cout << "isolated " << found << " code sum " << sum << " left " << n - count - found << endl;
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 5 && (std::string(argv[1]) == "--tail" || std::string(argv[1]) == "--seed")) {
        setup();
        return tail(argc, argv);
    }
    if (argc == 5 && std::string(argv[1]) == "--trace") {
        setup();
        return trace_rows(argv[2], argv[3], std::stoul(argv[4]));
    }
    if (argc != 5) {
        std::cerr << "usage: block labels projected certificate samples\n";
        return 2;
    }
    setup();
    System system;
    std::vector<Row> quad, cubic;
    std::ifstream labels(argv[1]), cert(argv[3], std::ios::binary);
    std::ofstream samples(argv[4]);
    {
        Lookup bin(24), ext(26);
        std::vector<Row> table(columns);
        for (auto &a : table) {
            check(bool(labels >> a.h >> a.p), "short label table");
            bin.mark(a.h >> 2);
            U p = a.p;
            for (int i = 0; i < 8; i++) {
                ext.mark(p);
                p = square(p);
            }
        }
        labels >> std::ws;
        check(labels.eof());
        bin.build(columns);
        ext.build(columns * 8);
        auto byte = [&]() {
            int v = cert.get();
            check(v >= 0, "truncated certificate");
            return U(v);
        };
        for (U j = 0; j < columns; j++) {
            auto a = table[j];
            bin.ids[bin.rank(a.h >> 2)] = j;
            U header = byte();
            U nq = header & 15, nc = header >> 4;
            for (U i = 0; i < nq + nc; i++) {
                U lo = byte();
                a.c = lo + (byte() << 8);
                (i < nq ? quad : cubic).push_back(a);
            }
            for (int i = 0; i < 8; i++) {
                ext.ids[ext.rank(a.p)] = j;
                a.p = square(a.p);
            }
        }
        check(cert.peek() == EOF, "trailing certificate data");
        std::ifstream extra(argv[2], std::ios::binary);
        for (U i = 0; i < 1135615; i++) {
            U n;
            check(extra.read((char *)&n, 4) && n <= 131);
            std::vector<U> r(n);
            check(bool(extra.read((char *)r.data(), 4 * n)));
            for (auto &h : r) {
                U j = bin.find(h >> 2);
                check(j < columns && table[j].h == h);
                h = j;
            }
            std::sort(r.begin(), r.end());
            r.erase(std::unique(r.begin(), r.end()), r.end());
            system.add(r);
        }
        check(extra.peek() == EOF);
        pencils<20>(quad, bin, ext, system, samples);
        pencils<21>(cubic, bin, ext, system, samples);
        check(bool(samples.flush()));
    }
    U pivots = system.solve();
    check(pivots == columns);
    std::cout << quad.size() << " " << cubic.size() << " " << pivots << std::endl;
}
