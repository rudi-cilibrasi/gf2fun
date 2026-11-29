// Enumerate signed powers in the three-prime quotient. The Python entry point
// checks counts, resolves any 64-bit collisions and supplies the certified logs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <parallel/algorithm>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Wide = __uint128_t;

using Word = uint64_t;
constexpr int n = 1229, p1 = 36871, p2 = 46703;
constexpr Wide decimal(const char *p) {
    Wide v = 0;
    while (*p)
        v = 10 * v + (*p++ - '0');
    return v;
}
constexpr Wide p3 = decimal("10543179280661916121033");
Wide multiply_mod(Wide a, Wide b) {
    Wide v = 0;
    while (b) {
        if (b & 1)
            v = (v + a) % p3;
        a = a * 2 % p3;
        b >>= 1;
    }
    return v;
}
Wide power_mod(Wide a, Wide b) {
    Wide r = 1;
    while (b) {
        if (b & 1)
            r = multiply_mod(r, a);
        a = multiply_mod(a, a);
        b >>= 1;
    }
    return r;
}
struct Residues {
    int a = 0, b = 0;
    Wide c = 0;
};
struct Shift {
    short k = -1, s = 0;
};
auto shifts(int p) {
    std::vector<Shift> z(p);
    for (int a = 1; a < p; a++)
        if (z[a].k < 0) {
            int w = a;
            for (int k = 0; k < n; k++) {
                if (z[w].k >= 0 || z[p - w].k >= 0)
                    throw std::runtime_error("inconsistent small-prime orbit");
                z[w] = {short((n - k) % n), 1};
                z[p - w] = {short((n - k) % n), -1};
                w = w * 2 % p;
            }
            if (w != a)
                throw std::runtime_error("small-prime orbit length");
        }
    return z;
}
// For a nonzero residue, record the unique sign and shift mapping it to the
// least positive member of its signed Frobenius orbit.
const auto first_shifts = shifts(p1), second_shifts = shifts(p2);
Residues ratio(Residues x, Residues y) {
    auto inv = [](int x, int p) {
        Word z = 1, v = x;
        for (int e = p - 2; e; e >>= 1) {
            if (e & 1)
                z = z * v % p;
            v = v * v % p;
        }
        return z;
    };
    return {int(x.a * inv(y.a, p1) % p1), int(x.b * inv(y.b, p2) % p2),
            multiply_mod(x.c, power_mod(y.c, p3 - 2))};
}
struct Tables {
    Residues at[2][2 * n];
    explicit Tables(Residues x) {
        for (int i = 0; i < 2 * n; i++) {
            at[0][i] = x;
            at[1][i] = {(p1 - x.a) % p1, (p2 - x.b) % p2, x.c ? p3 - x.c : 0};
            x = {(2 * x.a) % p1, (2 * x.b) % p2, 2 * x.c % p3};
        }
        if (at[0][0].a != at[0][n].a || at[0][0].b != at[0][n].b || at[0][0].c != at[0][n].c)
            throw std::runtime_error("noncyclic powers");
    }
};
struct Term {
    const Tables *t;
    int i, neg;
};
Residues log_residues[3] = {{1, 1, 1}, {}, {}};
Word fingerprint(Wide v) {
    return static_cast<Word>(v) ^ static_cast<Word>(v >> 64) * 0x9e3779b97f4a7c15ULL;
}
// If both small residues vanish, exponentiation by 2n is invariant under
// signed Frobenius modulo p3. A collision of the 64-bit tags is only a lead.
template <int L> inline Word key(const std::array<Term, L> &terms) {
    int a = 0;
    for (auto t : terms)
        a += t.t->at[t.neg][t.i].a;
    Shift s = first_shifts[a % p1];
    if (s.k < 0) {
        int b = 0;
        for (auto t : terms)
            b += t.t->at[t.neg][t.i].b;
        s = second_shifts[b % p2];
    }
    Wide v = 0;
    for (auto t : terms)
        v += t.t->at[t.neg][t.i + std::max<int>(s.k, 0)].c;
    while (v >= p3)
        v -= p3;
    if (s.k < 0)
        return fingerprint(power_mod(v, 2 * n));
    if (s.s < 0 && v)
        v = p3 - v;
    return fingerprint(v);
}
const Tables one(log_residues[0]);
struct Hash {
    std::vector<Word> tab;
    bool zero = false;
    size_t size = 0;
    explicit Hash(size_t e) : tab(size_t(1) << e) {}
    size_t pos(Word v) const {
        return (v * 0xd6e8feb86659fd93ULL) >> (64 - __builtin_ctzll(tab.size()));
    }
    void add(Word v) {
        if (!v) {
            if (!zero)
                size++;
            zero = true;
            return;
        }
        size_t i = pos(v);
        while (tab[i] && tab[i] != v)
            i = (i + 1) & (tab.size() - 1);
        if (!tab[i]) {
            tab[i] = v;
            ++size;
        }
    }
    bool has(Word v) const {
        if (!v)
            return zero;
        size_t i = pos(v);
        while (tab[i]) {
            if (tab[i] == v)
                return true;
            i = (i + 1) & (tab.size() - 1);
        }
        return false;
    }
};
// Four terms on the longer side are separate. Normalize a shorter-side term
// to +lambda at position 0 and enumerate the at most two remaining terms.
template <class F> void mixed(int source, int dest, int mult, F visit) {
    Tables r(ratio(log_residues[source], log_residues[dest]));
    const Tables *q = &r, *b = &one;
    auto t0 = Term{q, 0, 0};
    visit(key<1>({t0}), 1, 0, 0, 0, 0);
    for (int i = 0; i < n; i++)
        for (int s = 0; s < 2; s++) {
            Term a{b, i, s};
            visit(key<2>({t0, a}), 1, 1, i, s, 0);
            for (int j = i + 1; j < n; j++)
                for (int t = 0; t < 2; t++)
                    visit(key<3>({t0, a, {b, j, t}}), 1, 2, i * n + j, 2 * s + t, 0);
        }
    for (int i = 1; i <= n / 2; i++)
        for (int s = 0; s < 2; s++) {
            Term a{q, i, s};
            visit(key<2>({t0, a}), 2, 0, i, s, 0);
            for (int j = 0; j < n; j++)
                for (int t = 0; t < 2; t++)
                    visit(key<3>({t0, a, {b, j, t}}), 2, 1, i * n + j, 2 * s + t, 0);
        }
    for (int i = 1; 3 * i <= n; i++)
        for (int j = i; j <= n - 2 * i; j++) {
            int k = n - i - j;
            if (i == k && j > i)
                continue;
            for (int s = 0; s < 2; s++)
                for (int t = 0; t < 2; t++)
                    visit(key<3>({t0, {q, i, s}, {q, i + j, t}}), 3, 0, i * n + j, 2 * s + t, 0);
        }
    for (int i = 1; i <= mult; i++) {
        Residues x{int(Word(i) * r.at[0][0].a % p1), int(Word(i) * r.at[0][0].b % p2),
                   Wide(i) * r.at[0][0].c % p3};
        Shift s = first_shifts[x.a];
        if (s.k < 0)
            s = second_shifts[x.b];
        Wide v;
        if (s.k < 0)
            v = power_mod(x.c, 2 * n);
        else {
            v = Wide(i) * q->at[0][s.k].c % p3;
            if (s.s < 0 && v)
                v = p3 - v;
        }
        visit(fingerprint(v), 0, 0, i, 0, 0);
    }
}
// A support has a unique least cyclic rotation of its gap tuple since n is prime.
bool least_rotation(int a, int b, int c, int d) {
    std::array<int, 4> x = {a, b, c, d};
    return (a != b || x < std::array<int, 4>{b, c, d, a}) &&
           (a != c || x < std::array<int, 4>{c, d, a, b}) &&
           (a != d || x < std::array<int, 4>{d, a, b, c});
}
// Gap zero is reserved for enumerate_words of lengths 1, 2 and 3. Other shards have
// first gap u in a normalized four-term word whose least_rotation coefficient is +1.
template <class F> void enumerate_words(int u, F visit) {
    if (!u) {
        visit(1, 0, 0, 0, 0);
        for (int a = 1; a <= n / 2; a++)
            for (int s = 0; s < 2; s++)
                visit(2, a, 0, 0, s);
        for (int a = 1; 3 * a <= n; a++)
            for (int b = a; b <= n - 2 * a; b++) {
                int c = n - a - b;
                if (a == c && b > a)
                    continue;
                for (int s = 0; s < 4; s++)
                    visit(3, a, a + b, 0, s);
            }
        return;
    }
    for (int b = u; b <= n - 3 * u; b++)
        for (int c = u; c <= n - 2 * u - b; c++) {
            int d = n - u - b - c;
            if (!least_rotation(u, b, c, d))
                continue;
            for (int s = 0; s < 8; s++)
                visit(4, u, u + b, u + b + c, s);
        }
}
Word word_key(const Tables &x, int k, int i, int j, int l, int signs) {
    Term a{&x, 0, 0}, b{&x, i, signs & 1}, c{&x, j, (signs >> 1) & 1}, d{&x, l, (signs >> 2) & 1};
    if (k == 4)
        return key<4>({a, b, c, d});
    if (k == 3)
        return key<3>({a, b, c});
    if (k == 2)
        return key<2>({a, b});
    return key<1>({a});
}
void scaled_catalogues(const std::string &directory) {
    constexpr size_t two = 1229, three = 1005733;
    constexpr int boundary = 127, end = 65535;
    constexpr size_t total = 63 * three + ((end - boundary) / 2) * two;
    for (int which = 0; which < 3; ++which) {
        std::vector<Word> keys(total);
        const auto base = log_residues[which];
#pragma omp parallel for schedule(dynamic, 8)
        for (int m = 3; m <= end; m += 2) {
            Tables scaled(
                {int(Word(m) * base.a % p1), int(Word(m) * base.b % p2), Wide(m) * base.c % p3});
            const size_t first =
                m <= boundary ? ((m - 3) / 2) * three : 63 * three + ((m - 129) / 2) * two;
            size_t pos = first;
            if (m <= boundary) {
                enumerate_words(0, [&](int k, int a, int b, int c, int signs) {
                    keys[pos++] = word_key(scaled, k, a, b, c, signs);
                });
            } else {
                keys[pos++] = word_key(scaled, 1, 0, 0, 0, 0);
                for (int a = 1; a <= n / 2; a++)
                    for (int sign : {0, 1})
                        keys[pos++] = word_key(scaled, 2, a, 0, 0, sign);
            }
            if (pos - first != (m <= boundary ? three : two))
                throw std::runtime_error("incorrect number of scaled words");
        }
        std::ofstream out(directory + "/308-" + std::to_string(which) + ".bin", std::ios::binary);
        out.write(reinterpret_cast<const char *>(keys.data()), keys.size() * sizeof(Word));
        if (!out)
            throw std::runtime_error("unable to write scaled catalogue");
        std::cout << "scaled " << which << " " << total << "\n";
    }
}
void controls() {
    // Check the rotation convention independently in all three normalizing branches.
    for (const Residues seed : {Residues{2, 3, 5}, Residues{0, 7, 11}, Residues{0, 0, 13}}) {
        Tables table(seed);
        const Word expected = key<1>({Term{&table, 0, 0}});
        for (int shift = 0; shift < n; shift++)
            for (int neg : {0, 1})
                if (key<1>({Term{&table, shift, neg}}) != expected)
                    throw std::runtime_error("signed Frobenius control");
    }
    // The planted ratio minus 2^113 plus 2^480 equals the four-term reference.
    Residues planted{};
    for (const auto &term : std::array<std::pair<int, int>, 6>{
             {{0, 0}, {19, 1}, {331, 0}, {906, 1}, {113, 0}, {480, 1}}}) {
        auto t = one.at[term.second][term.first];
        planted = {(planted.a + t.a) % p1, (planted.b + t.b) % p2, (planted.c + t.c) % p3};
    }
    auto saved = log_residues[1];
    log_residues[1] = planted;
    const Word target = word_key(one, 4, 19, 331, 906, 5);
    int positives = 0;
    mixed(1, 0, 0, [&](Word tag, int a, int b, int indices, int signs, int) {
        if (a == 1 && b == 2 && indices == 113 * n + 480 && signs == 2 && tag == target)
            positives++;
    });
    log_residues[1] = saved;
    if (positives != 1)
        throw std::runtime_error("four-term versus mixed control");
    std::cout << "signed rotations and planted mixed relation verified\n";
}
int main(int argc, char **argv) {
    std::cout.setf(std::ios::unitbuf);
    if (argc != 6)
        throw std::runtime_error("filter dir small_integer_max first_gap last_gap");
    std::string cmd = argv[1], dir = argv[2];
    int mult = std::stoi(argv[3]), lo = std::stoi(argv[4]), hi = std::stoi(argv[5]);
    for (auto &r : log_residues) {
        std::string large;
        if (!(std::cin >> r.a >> r.b >> large))
            throw std::runtime_error("missing logarithm");
        r.c = decimal(large.c_str());
    }
    if (log_residues[0].a != 1 || log_residues[0].b != 1 || log_residues[0].c != 1)
        throw std::runtime_error("generator logarithm");
    if (lo < 0 || hi < lo || hi > n / 4 + (cmd == "join") || mult < 0)
        throw std::runtime_error("invalid range");
    if (cmd == "scaled") {
        scaled_catalogues(dir);
        return 0;
    }
    if (cmd == "control") {
        controls();
        return 0;
    }
    if (cmd == "scan") {
        Hash hash(27);
        std::vector<Word> keys[6];
        int source[6], dest[6], ix = 0;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                if (i != j) {
                    source[ix] = i;
                    dest[ix++] = j;
                }
#pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < 6; i++)
            mixed(source[i], dest[i], mult,
                  [&](Word v, int, int, int, int, int) { keys[i].push_back(v); });
        for (auto &v : keys) {
            std::cout << "mixed rows " << v.size() << "\n";
            for (Word k : v)
                hash.add(k);
            std::vector<Word>().swap(v);
        }
        std::cout << "mixed distinct tags " << hash.size << "\n";
        Tables v1(log_residues[1]), v2(log_residues[2]);
        long long total = 0, hits = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : total, hits)
        for (int u = lo; u <= hi; u++) {
            std::vector<Word> values[3];
            enumerate_words(u, [&](int k, int i, int j, int l, int s) {
                Word h = word_key(one, k, i, j, l, s);
                values[0].push_back(h);
                values[1].push_back(word_key(v1, k, i, j, l, s));
                values[2].push_back(word_key(v2, k, i, j, l, s));
                if (hash.has(h)) {
#pragma omp critical
                    std::cout << "mixed prehit " << h << " " << k << " " << i << " " << j << " "
                              << l << " " << s << "\n";
                    hits++;
                }
            });
            for (int z = 0; z < 3; z++) {
                std::ofstream file(dir + "/" + std::to_string(u) + "-" + std::to_string(z) + ".bin",
                                   std::ios::binary);
                file.write(reinterpret_cast<const char *>(values[z].data()),
                           values[z].size() * sizeof(Word));
                if (!file)
                    throw std::runtime_error("failed write");
            }
            total += values[0].size();
        }
        std::cout << "scanned " << lo << " " << hi << " rows " << total << " mixed prehits " << hits
                  << "\n";
    } else if (cmd == "join") {
        std::vector<Word> data[3];
        for (int z = 0; z < 3; z++) {
            auto &x = data[z];
            x.reserve(hi > n / 4 ? 730000000 : 630000000);
            for (int u = lo; u <= hi; u++) {
                std::ifstream f(dir + "/" + std::to_string(u) + "-" + std::to_string(z) + ".bin",
                                std::ios::binary | std::ios::ate);
                if (!f)
                    throw std::runtime_error("missing shard");
                size_t b = f.tellg();
                if (b % sizeof(Word))
                    throw std::runtime_error("misaligned shard");
                size_t pos = x.size();
                x.resize(pos + b / 8);
                f.seekg(0);
                f.read(reinterpret_cast<char *>(x.data() + pos), b);
                if (!f)
                    throw std::runtime_error("short shard");
            }
            __gnu_parallel::sort(x.begin(), x.end());
            std::cout << "sorted " << z << " " << x.size() << "\n";
            for (int j = 0; j < z; j++) {
                const auto &y = data[j];
                auto a = x.cbegin(), b = y.cbegin();
                long long hits = 0;
                while (a != x.end() && b != y.end()) {
                    if (*a < *b)
                        a++;
                    else if (*a > *b)
                        b++;
                    else {
                        const auto key = *a;
                        auto next_x = std::upper_bound(a, x.cend(), key);
                        auto next_y = std::upper_bound(b, y.end(), key);
                        std::cout << "direct prehit " << z << " " << j << " " << key << " "
                                  << (next_x - a) << " " << (next_y - b) << "\n";
                        a = next_x;
                        b = next_y;
                        hits++;
                    }
                }
                std::cout << "joined " << z << " " << j << " prehits " << hits << "\n";
            }
        }
    } else
        throw std::runtime_error("unrecognized command");
}
