// Compare minimal polynomials under reduced rational maps by split resultants.
// Input and independent exact checks are handled by check_1229_rational_transfers.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int n = 1229;
using Ratio = std::pair<int, int>;
using Triple = std::array<int, 3>;

int degree(int f) { return f ? 31 - __builtin_clz(unsigned(f)) : -1; }

int polynomial_gcd(int a, int b) {
    while (b) {
        while (degree(a) >= degree(b))
            a ^= b << (degree(a) - degree(b));
        std::swap(a, b);
    }
    return a;
}

int reverse(int mask, int d) {
    int result = 0;
    for (int i = 0; i <= d; ++i)
        result |= ((mask >> i) & 1) << (d - i);
    return result;
}

struct Catalogue {
    std::vector<Triple> sparse;
    std::vector<std::vector<int>> dense;
    std::vector<std::array<unsigned char, 154>> references;
    size_t size() const { return sparse.size() + dense.size(); }
};

struct Point {
    int representative;
    int multiplier;
};

struct Fiber {
    size_t field;
    int point;
    int leading;
    std::vector<Point> roots;
};

struct Plan {
    Ratio map;
    std::vector<Fiber> probes;
};

class Field {
  public:
    const int bits, order;
    int log_modulus;
    std::vector<int> exp, log, period;
    std::vector<uint16_t> stored_log;
    std::vector<Point> orbit;
    std::vector<std::vector<int>> values;
    std::map<int, std::vector<uint16_t>> columns, reference_columns;

    Field(int m, int modulus, int limit)
        : bits(m), order((1 << m) - 1), exp(order), log(order + 1, -1), period(order + 1),
          orbit(order + 1, {-1, 0}) {
        log_modulus = order;
        while (log_modulus > 65535 || order % log_modulus)
            --log_modulus;
        int x = 1;
        for (int i = 0; i < order; ++i) {
            if (log[x] != -1) throw std::runtime_error("nonprimitive auxiliary generator");
            log[x] = i;
            exp[i] = x;
            x <<= 1;
            if (x > order) x ^= modulus;
        }
        stored_log.resize(order + 1);
        for (int v = 1; v <= order; ++v)
            stored_log[v] = uint16_t(log[v] % log_modulus);
        if (x != 1) throw std::runtime_error("field generator did not close");
        for (int a = 1; a <= order; ++a) {
            if (orbit[a].representative >= 0) continue;
            int b = a, j = 0;
            do {
                orbit[b] = {a, 1 << j};
                b = exp[2 * log[b] % order];
                ++j;
            } while (b != a);
            period[a] = j;
        }
        values.assign(limit, std::vector<int>(order + 1));
        std::fill(values[1].begin(), values[1].end(), 1);
        for (int mask = 2; mask < limit; ++mask)
            for (int point = 0; point <= order; ++point) {
                int a = values[mask / 2][point];
                int v = a && point ? exp[(log[a] + log[point]) % order] : 0;
                values[mask][point] = v ^ (mask & 1);
            }
    }

    void add_probes(Plan &plan, size_t field_index) const {
        auto [a, b] = plan.map;
        int d = degree(std::max(a, b));
        std::vector<int> first(order + 1, -1), next(order + 1, -1), counts(order + 1);
        for (int x = 1; x <= order; ++x) {
            int u = values[a][x], v = values[b][x];
            if (!u || !v) continue;
            int y = exp[(log[u] - log[v] + order) % order];
            if (period[y] != bits) continue; // Only the first point in its orbit.
            ++counts[y];
            next[x] = first[y];
            first[y] = x;
        }
        for (int y = 2; y <= order && plan.probes.size() < 4; ++y) {
            if (counts[y] != d) continue;
            int lc = (a >> d) ^ ((b >> d) * y);
            if (!lc) throw std::runtime_error("split fiber has missing leading term");
            Fiber fiber{field_index, y, n * log[lc], {}};
            for (int x = first[y]; x >= 0; x = next[x])
                fiber.roots.push_back(orbit[x]);
            plan.probes.push_back(std::move(fiber));
        }
    }

    void fill_column(int point, const Catalogue &polys) {
        std::array<int, n + 1> p{};
        for (int i = 0; i <= n; ++i)
            p[i] = exp[(log[point] * i) % order];
        auto &column = columns.at(point);
        column.resize(polys.size());
        size_t j = 0;
        auto append = [&](int v) {
            if (!v) throw std::runtime_error("catalogue polynomial vanishes in auxiliary field");
            column[j++] = stored_log[v];
        };
        int constant = p[n] ^ 1;
        for (auto t : polys.sparse)
            append(constant ^ p[t[0]] ^ p[t[1]] ^ p[t[2]]);
        for (const auto &terms : polys.dense) {
            int v = 0;
            for (int i : terms)
                v ^= p[i];
            append(v);
        }
    }
    // Evaluate four points simultaneously by linearity on each coefficient byte.
    void fill_references(const Catalogue &polys) {
        std::vector<int> needed;
        for (const auto &entry : reference_columns)
            needed.push_back(entry.first);
#pragma omp parallel for schedule(dynamic)
        for (size_t j = 0; j < needed.size(); j += 4) {
            uint64_t table[154][256]{};
            size_t lanes = std::min(size_t(4), needed.size() - j);
            for (size_t k = 0; k < lanes; ++k) {
                int point = needed[j + k];
                if (bits > 16) throw std::runtime_error("reference fingerprint fields exceed 16 bits");
                reference_columns.at(point).resize(polys.references.size());
                for (int i = 0; i <= n; ++i)
                    table[i / 8][1 << (i % 8)] |= uint64_t(exp[log[point] * i % order]) << (16 * k);
            }
            for (auto &block : table)
                for (int v = 1; v < 256; ++v)
                    if (v & (v - 1)) block[v] = block[v & (v - 1)] ^ block[v & -v];
            std::array<uint16_t *, 4> output{};
            for (size_t k = 0; k < lanes; ++k)
                output[k] = reference_columns.at(needed[j + k]).data();
            for (size_t i = 0; i < polys.references.size(); ++i) {
                uint64_t value = 0;
                for (size_t b = 0; b < 154; ++b)
                    value ^= table[b][polys.references[i][b]];
                for (size_t k = 0; k < lanes; ++k) {
                    uint16_t v = uint16_t(value >> (16 * k));
                    if (!v) throw std::runtime_error("reference polynomial has a small-field root");
                    output[k][i] = stored_log[v];
                }
            }
        }
    }
};

struct Match {
    int u, v, source, target;
};

std::vector<Match> search(const Plan &plan, const std::vector<Field> &fields, const Catalogue &polys) {
    const size_t count = polys.size();
    bool references = !polys.references.empty();
    size_t sources = references ? polys.references.size() : count;
    std::vector<uint64_t> source(sources), target(count), sums(sources);
    for (const Fiber &probe : plan.probes) {
        const Field &f = fields[probe.field];
        std::fill(sums.begin(), sums.end(), uint64_t(probe.leading));
        for (auto root : probe.roots) {
            const auto &column = (references ? f.reference_columns : f.columns).at(root.representative);
            for (size_t i = 0; i < sources; ++i)
                sums[i] += uint64_t(root.multiplier) * column[i];
        }
        const auto &column = f.columns.at(probe.point);
        for (size_t i = 0; i < sources; ++i) {
            // Reduction modulo 2^bits-1, with the log of one encoded as zero.
            uint64_t v = sums[i];
            v = (v & f.order) + (v >> f.bits);
            v = (v & f.order) + (v >> f.bits);
            v = (v & f.order) + (v >> f.bits);
            if (v >= unsigned(f.order)) v -= f.order;
            if (f.log_modulus != f.order) v %= f.log_modulus;
            source[i] = (source[i] << 16) | v;
        }
        for (size_t i = 0; i < count; ++i)
            target[i] = (target[i] << 16) | column[i];
    }
    size_t buckets = 1;
    while (buckets < 2 * count)
        buckets *= 2;
    std::vector<int> head(buckets, -1), next(count);
    auto bucket = [buckets](uint64_t x) {
        x ^= x >> 30;
        x *= UINT64_C(0xbf58476d1ce4e5b9);
        x ^= x >> 27;
        return (x & (buckets - 1));
    };
    for (size_t j = 0; j < count; ++j) {
        size_t h = bucket(target[j]);
        next[j] = head[h];
        head[h] = int(j);
    }
    std::vector<Match> matches;
    for (size_t i = 0; i < sources; ++i)
        for (int j = head[bucket(source[i])]; j != -1; j = next[j])
            if (source[i] == target[j]) matches.push_back({plan.map.first, plan.map.second, int(i), j});
    return matches;
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) throw std::runtime_error("expected degree and optional reference cache");
    int bound = std::stoi(argv[1]);
    if (bound < 1 || bound > 7) throw std::runtime_error("degree must be in 1..7");
    size_t ns, nd;
    if (!(std::cin >> ns >> nd)) throw std::runtime_error("missing catalogue");
    Catalogue polys;
    polys.sparse.resize(ns);
    for (auto &t : polys.sparse)
        std::cin >> t[0] >> t[1] >> t[2];
    for (size_t j = 0; j < nd; ++j) {
        int length;
        std::cin >> length;
        std::vector<int> terms(length);
        for (int &i : terms)
            std::cin >> i;
        if (terms.empty() || terms.back() != n || terms.front() != 0)
            throw std::runtime_error("invalid dense support");
        polys.dense.push_back(std::move(terms));
    }
    if (!std::cin) throw std::runtime_error("truncated catalogue");
    bool references = argc == 3;
    if (references) {
        if (bound > 5) throw std::runtime_error("reference search supports degrees through five");
        std::ifstream input(argv[2], std::ios::binary);
        polys.references.resize(1304685);
        auto bytes = polys.references.size() * 154;
        if (!input.read(reinterpret_cast<char *>(polys.references.data()), bytes) || input.peek() != EOF)
            throw std::runtime_error("invalid reference table size");
    }
    int limit = 1 << (bound + 1);
    std::vector<Plan> plans;
    for (int a = 1; a < limit; ++a)
        for (int b = 1; b < limit; ++b) {
            if (!((a | b) & 0xaaaa) || polynomial_gcd(a, b) != 1) continue;
            int d = degree(std::max(a, b)), u = reverse(a, d), v = reverse(b, d);
            Ratio r{a, b};
            const auto representative =
                references ? std::min(r, Ratio(b, a)) : std::min({r, Ratio(b, a), Ratio(u, v), Ratio(v, u)});
            if ((!references && r == Ratio(1, 2)) || r != representative) continue;
            plans.push_back({r, {}});
        }
    std::vector<Field> fields;
    std::vector<Ratio> auxiliaries{{16, 0x1100b}, {12, 0x1053}, {15, 0x8003}, {18, 0x40027}, {20, 0x100009}};
    if (references) std::swap(auxiliaries[0], auxiliaries[1]);
    for (auto [bits, modulus] : auxiliaries) {
        if (std::all_of(plans.begin(), plans.end(), [](const Plan &p) { return p.probes.size() == 4; }))
            break;
        size_t k = fields.size();
        fields.emplace_back(bits, modulus, limit);
        const auto &field = fields.back();
#pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < plans.size(); ++i)
            if (plans[i].probes.size() < 4) field.add_probes(plans[i], k);
    }
    for (auto &f : fields) {
        f.values.clear();
        f.orbit.clear();
        f.period.clear();
    }
    size_t three = 0;
    for (const auto &p : plans) {
        if (p.probes.size() < 3) {
            std::cerr << "insufficient split fibers for " << p.map.first << '/' << p.map.second << '\n';
            return 2;
        }
        if (p.probes.size() == 3) ++three;
    }
    auto register_columns = [&](size_t lo, size_t hi, bool permanent) {
        for (size_t i = lo; i < hi; ++i) {
            for (const auto &probe : plans[i].probes) {
                auto &f = fields[probe.field];
                if ((f.bits <= 16) != permanent) continue;
                f.columns.try_emplace(probe.point);
                auto &source_columns = references ? f.reference_columns : f.columns;
                for (auto root : probe.roots)
                    source_columns.try_emplace(root.representative);
            }
        }
        for (auto &f : fields) {
            if ((f.bits <= 16) != permanent) continue;
            std::vector<int> needed;
            for (const auto &entry : f.columns)
                needed.push_back(entry.first);
#pragma omp parallel for schedule(dynamic)
            for (size_t i = 0; i < needed.size(); ++i)
                f.fill_column(needed[i], polys);
            if (references) f.fill_references(polys);
        }
    };
    register_columns(0, plans.size(), true);
    std::vector<std::vector<Match>> answers(plans.size());
    for (size_t lo = 0; lo < plans.size(); lo += 256) {
        const size_t hi = std::min(lo + 256, plans.size());
        register_columns(lo, hi, false);
#pragma omp parallel for schedule(dynamic)
        for (size_t i = lo; i < hi; ++i)
            answers[i] = search(plans[i], fields, polys);
        for (auto &f : fields)
            if (f.bits > 16) {
                f.columns.clear();
                f.reference_columns.clear();
            }
    }
    std::cerr << three << " classes used three probes; all others used four.\n";
    for (size_t i = 0; i < plans.size(); ++i) {
        std::cout << "map " << plans[i].map.first << ' ' << plans[i].map.second << '\n';
        for (auto m : answers[i])
            std::cout << "hit " << m.u << ' ' << m.v << ' ' << m.source << ' ' << m.target << '\n';
    }
    std::cerr << plans.size() << " nontrivial map classes on " << polys.size() << " polynomials\n";
}
