// Check asymmetric norm quotients in model 21149, sharing the degree-34
// coordinate transform across all eight shapes and both root orientations.
// Build with C++17, -O3 -march=native -fopenmp and NTL.
#define GF2FUN_HERMITIAN_BASIS_DEGREE 35
#include "check_1229_hermitian_relations.cpp"
#include <omp.h>
namespace {
constexpr int width = (n + 63) / 64;
using Bits = std::array<Word, width>;
bool getbit(const Bits &a, int i) { return a[i / 64] >> (i % 64) & 1; }
void put(Bits &a, int i) { a[i / 64] |= 1UL << (i % 64); }
void plus(Bits &a, const Bits &b) {
    for (int j = 0; j < width; j++)
        a[j] ^= b[j];
}
Bits convert(const GF2X &x) {
    Bits a{};
    for (long j = 0; j < x.xrep.length(); j++)
        a[j] = x.xrep[j];
    return a;
}
// The first 1225 coordinates are Hermitian columns in nested degree order.
// Four binary monomials complete a field basis.
struct FieldCoordinates {
    std::vector<std::array<Bits, 256>> lookup;
    FieldCoordinates(const std::vector<GF2X> &columns) : lookup((n + 7) / 8) {
        std::array<Bits, n> piv{}, trans{};
        int count = 0;
        auto insert = [&](Bits a) {
            Bits b{};
            put(b, count);
            for (int i = n - 1; i >= 0; i--)
                if (getbit(a, i)) {
                    if (getbit(piv[i], i)) {
                        plus(a, piv[i]);
                        plus(b, trans[i]);
                    } else {
                        piv[i] = a;
                        trans[i] = b;
                        count++;
                        return true;
                    }
                }
            return false;
        };
        for (const auto &v : columns)
            if (!insert(convert(v)))
                throw std::runtime_error("dependent Hermitian column");
        for (int j = 0; count < n && j < n; j++) {
            Bits a{};
            put(a, j);
            insert(a);
        }
        if (count != n)
            throw std::runtime_error("incomplete binary field basis");
        for (int i = 0; i < n; i++) {
            Bits col = trans[i];
            for (int j = 0; j < i; j++)
                if (getbit(piv[i], j))
                    plus(col, lookup[j / 8][1 << (j % 8)]);
            lookup[i / 8][1 << (i % 8)] = col;
        }
        for (auto &row : lookup)
            for (int i = 1; i < 256; i++)
                if (i & (i - 1)) {
                    row[i] = row[i & (i - 1)];
                    plus(row[i], row[i & (-i)]);
                }
        for (unsigned i = 0; i < columns.size(); i++) {
            Bits b{};
            put(b, i);
            if ((*this)(columns[i]) != b)
                throw std::runtime_error("coordinate forward check");
        }
    }
    Bits operator()(const GF2X &x) const {
        const auto *bytes = (const unsigned char *)x.xrep.elts();
        Bits result{};
        for (size_t k = 0; k < std::min(lookup.size(), size_t(8 * x.xrep.length())); k++)
            plus(result, lookup[k][bytes[k]]);
        return result;
    }
};
int gfprod(int a, int b) {
    int c = a * ((b & 1) != 0) ^ (a * ((b >> 1) != 0) << 1);
    return c & 4 ? c ^ 7 : c;
}
int entry(const Bits &u, int i, int j) {
    if (i == j)
        return getbit(u, i * i);
    if (i < j) {
        int c = entry(u, j, i);
        return c ^ (c >> 1);
    }
    int k = i * i + 1 + 2 * j;
    return int(getbit(u, k)) + (int(getbit(u, k + 1)) << 1);
}
bool rankone(const Bits &v, int D) {
    int p = 0;
    while (p <= D && !getbit(v, p * p))
        p++;
    if (p > D)
        return false;
    for (int i = 0; i <= D; i++)
        for (int j = 0; j <= i; j++) {
            int t = entry(v, j, p);
            if (entry(v, i, j) != gfprod(entry(v, i, p), t ^ (t >> 1)))
                return false;
        }
    return true;
}
NTL::ZZ coefficients(const Bits &v, int d) {
    int pivot = 0;
    while (pivot <= d && !getbit(v, pivot * pivot))
        pivot++;
    if (pivot > d)
        throw std::runtime_error("zero proposed norm factor");
    NTL::ZZ result(0);
    for (int i = d; i >= 0; i--)
        result = (result << 2) + entry(v, i, pivot);
    return result;
}
GF2X norm_at(const NTL::ZZ &c, int d, const ExtensionElement &x, const GF2XModulus &field) {
    ExtensionElement value{};
    for (int i = d; i >= 0; i--) {
        value = multiply(value, x, field);
        if (NTL::bit(c, 2 * i))
            value.a += 1;
        if (NTL::bit(c, 2 * i + 1))
            value.b += 1;
    }
    return SqrMod(value.a + value.b, field) + MulMod(value.a, value.b, field);
}
// Retain the low Hermitian coordinates while eliminating the high ones.
// The matching right-hand coefficients provide the small Hermitian matrix.
struct Restriction {
    std::array<Bits, 445> piv{}, trans{};
    std::array<int, 445> age{};
    int stamp = 0;
    std::vector<std::pair<Bits, Bits>> relations(const std::vector<Bits> &columns, int a, int b) {
        int offset = (a + 1) * (a + 1);
        int vars = (b + 1) * (b + 1);
        std::vector<std::pair<Bits, Bits>> result;
        stamp++;
        for (int i = 0; i < vars; i++) {
            Bits u = columns[i], v{};
            put(v, i);
            bool installed = false;
            for (int k = width - 1; k >= offset / 64; k--) {
                Word mask = k == offset / 64 ? ~Word(0) << (offset % 64) : ~Word(0);
                while (u[k] & mask) {
                    int p = 64 * k + 63 - __builtin_clzl(u[k] & mask) - offset;
                    if (age[p] != stamp) {
                        age[p] = stamp;
                        piv[p] = u;
                        trans[p] = v;
                        installed = true;
                        break;
                    }
                    for (int j = 0; j <= k; j++)
                        u[j] ^= piv[p][j];
                    for (int j = 0; j <= (vars - 1) / 64; j++)
                        v[j] ^= trans[p][j];
                }
                if (installed)
                    break;
            }
            if (!installed)
                result.emplace_back(u, v);
        }
        return result;
    }
};
struct Totals {
    long nonzero = 0, hits = 0;
    int max = 0;
};
std::vector<std::pair<NTL::ZZ, NTL::ZZ>> test(Restriction &basis, const std::vector<Bits> &cols, int a,
                                              int b, Totals &out) {
    std::vector<std::pair<NTL::ZZ, NTL::ZZ>> solutions;
    auto kernel = basis.relations(cols, a, b);
    if (kernel.empty())
        return solutions;
    out.nonzero++;
    out.max = std::max(out.max, (int)kernel.size());
    if (kernel.size() > 15)
        throw std::runtime_error("large projected kernel");
    for (unsigned z = 1; z < (1u << kernel.size()); z++) {
        Bits u{}, v{};
        for (size_t j = 0; j < kernel.size(); j++)
            if (z >> j & 1) {
                plus(u, kernel[j].first);
                plus(v, kernel[j].second);
            }
        if (rankone(u, a) && rankone(v, b)) {
            out.hits++;
            solutions.emplace_back(coefficients(u, a), coefficients(v, b));
        }
    }
    return solutions;
}
} // namespace
int main() {
    GF2XModulus f(read_element());
    ExtensionElement x{read_element(), read_element()};
    const auto through_35 = hermitian_columns(x, f);
    const std::vector<GF2X> columns(through_35.begin(), through_35.begin() + 1225);
    FieldCoordinates coords(columns);
    // The final four coordinates are the quotient H/W_34. The additional
    // columns at height 35 generate all four coordinates.
    std::array<int, 4> last{};
    for (size_t j = 1225; j < through_35.size(); ++j) {
        int v = (coords(through_35[j])[1225 / 64] >> (1225 % 64)) & 15;
        for (int k = 3; k >= 0; --k)
            if (v >> k & 1) {
                if (last[k])
                    v ^= last[k];
                else {
                    last[k] = v;
                    break;
                }
            }
    }
    if (std::find(last.begin(), last.end(), 0) != last.end())
        throw std::runtime_error("the degree-35 Hermitian space does not span the field");
    const int lo[] = {20, 18, 17, 15, 13, 10, 7, 1};
    int nr, nc;
    if (!(std::cin >> nr >> nc) || nr < 1 || nc < 1 || nc > n)
        throw std::runtime_error("invalid sparse target count");
    std::vector<GF2X> targets;
    for (int j = 0; j < nr; j++) {
        GF2X r = read_element(), s = InvMod(r, f.val());
        for (int k = 0; k < nc; k++) {
            targets.push_back(r);
            targets.push_back(s);
            SqrMod(r, r, f);
            SqrMod(s, s, f);
        }
    }
    auto convert = [&](const GF2X &r, const GF2XModulus &field, int count) {
        std::vector<Bits> cols(count);
        for (int i = 0; i < count; i++)
            cols[i] = coords(MulMod(r, columns[i], field));
        return cols;
    };
    std::array<Totals, 8> totals{};
    double started = omp_get_wtime();
#pragma omp parallel
    {
        GF2XModulus field(f.val());
        Restriction basis;
        std::array<Totals, 8> local{};
#pragma omp for schedule(dynamic, 4)
        for (int t = 0; t < (int)targets.size(); t++) {
            auto cols = convert(targets[t], field, 441);
            for (int j = 0; j < 8; j++) {
                auto hits = test(basis, cols, 27 + j, lo[j], local[j]);
                for (const auto &[g, h] : hits) {
                    auto denominator = norm_at(h, lo[j], x, field);
                    if (IsZero(denominator) ||
                        norm_at(g, 27 + j, x, field) != MulMod(targets[t], denominator, field))
                        throw std::runtime_error("asymmetric root reconstruction failed");
#pragma omp critical
                    std::cout << "hit " << t << " " << 27 + j << " " << lo[j] << " " << g << " " << h
                              << std::endl;
                }
            }
        }
#pragma omp critical
        {
            for (int j = 0; j < 8; j++) {
                totals[j].nonzero += local[j].nonzero;
                totals[j].hits += local[j].hits;
                totals[j].max = std::max(totals[j].max, local[j].max);
            }
        }
    }
    Restriction basis;
    for (int j = 0; j < 8; j++) {
        int a = 27 + j, b = lo[j];
        auto numerator = columns[a * a];
        auto denominator = columns[b * b] + columns[b * b + 1] + 1;
        auto r = MulMod(numerator, InvMod(denominator, f.val()), f);
        Totals control;
        const auto hits = test(basis, convert(r, f, (b + 1) * (b + 1)), a, b, control);
        const auto expected = std::make_pair(NTL::power2_ZZ(2 * a), NTL::power2_ZZ(2 * b) + 1);
        if (std::find(hits.begin(), hits.end(), expected) == hits.end())
            throw std::runtime_error("incorrect normalized asymmetric control");
        if (!control.hits)
            throw std::runtime_error("missed asymmetric planted ratio");
        std::cout << a << " " << b << " " << targets.size() << " " << totals[j].nonzero << " "
                  << totals[j].max << " " << totals[j].hits << " " << control.hits << "\n";
    }
    std::cout << "seconds " << omp_get_wtime() - started << std::endl;
}
