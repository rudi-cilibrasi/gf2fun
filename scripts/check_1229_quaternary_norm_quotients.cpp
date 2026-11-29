// Check whether a sparse field element is a norm divided by any evaluated
// Hermitian form of height 26. Use -DGF2FUN_HERMITIAN_BASIS_DEGREE=25 to
// exercise the smaller cover. Build with C++17, -O3 -march=native -fopenmp, NTL.
#ifndef GF2FUN_HERMITIAN_BASIS_DEGREE
#define GF2FUN_HERMITIAN_BASIS_DEGREE 26
#endif
#include "check_1229_hermitian_relations.cpp"
#include <omp.h>

namespace {
static_assert(degree == 25 || degree == 26);
constexpr int small_words = (parameters + 63) / 64;
using Small = std::array<Word, small_words>;
bool bit(const Small &x, int i) { return x[i / 64] >> (i % 64) & 1; }
void add(Small &x, const Small &y) {
    for (int j = 0; j < small_words; j++)
        x[j] ^= y[j];
}
struct F4 {
    Small a{}, b{};
};
F4 times(const F4 &v, int c) {
    if (c == 0)
        return {};
    if (c == 1)
        return v;
    F4 u{v.b, v.a};
    add(u.b, v.b);
    if (c == 3) {
        add(u.a, v.a);
        add(u.b, v.b);
    }
    return u;
}
struct Equations {
    std::array<Small, parameters> pivots{};
    int rank = 0;
    void insert(Small a) {
        for (int w = small_words - 1; w >= 0; w--)
            while (a[w]) {
                int p = 64 * w + 63 - __builtin_clzl(a[w]);
                if (pivots[p][w]) {
                    for (int k = 0; k <= w; k++)
                        a[k] ^= pivots[p][k];
                } else {
                    pivots[p] = a;
                    ++rank;
                    return;
                }
            }
    }
    Small reduce(Small a, const Small &pivotmask) const {
        for (int w = small_words - 1; w >= 0; w--) {
            Word h;
            while ((h = a[w] & pivotmask[w])) {
                int p = 64 * w + 63 - __builtin_clzl(h);
                for (int j = 0; j <= w; j++)
                    a[j] ^= pivots[p][j];
            }
        }
        return a;
    }
    std::vector<Small> nullspace() const {
        std::vector<Small> result;
        for (int k = 0; k < parameters; k++)
            if (!bit(pivots[k], k)) {
                Small a{};
                a[k / 64] |= 1UL << (k % 64);
                for (int j = k + 1; j < parameters; j++)
                    if (bit(pivots[j], j)) {
                        Word z = 0;
                        for (int h = 0; h < small_words; h++)
                            z ^= a[h] & pivots[j][h];
                        if (__builtin_parityl(z))
                            a[j / 64] |= 1UL << (j % 64);
                    }
                result.push_back(a);
            }
        return result;
    }
};
constexpr int side = degree + 1;
using Matrix = std::array<F4, side * side>;
Matrix matrix(const std::vector<Dependency> &kernel, int offset) {
    std::array<Small, dimension> values{};
    for (int j = 0; j < parameters; j++)
        for (int e = 0; e < dimension; e++)
            if (kernel[j][(offset + e) / 64] >> ((offset + e) % 64) & 1)
                values[e][j / 64] |= 1UL << (j % 64);
    Matrix out{};
    for (int k = 0; k < side; k++) {
        out[k * side + k].a = values[k * k];
        for (int j = 0; j < k; j++) {
            F4 v{values[k * k + 1 + 2 * j], values[k * k + 2 + 2 * j]};
            out[k * side + j] = v;
            add(v.a, v.b);
            out[j * side + k] = v;
        }
    }
    return out;
}
using Direction = std::vector<int>;
std::vector<Direction> directions(int length) {
    std::vector<Direction> out;
    for (int p = 0; p < length; p++)
        for (int suffix = 0; suffix < (1 << (2 * (length - p - 1))); suffix++) {
            Direction d(length);
            d[p] = 1;
            for (int j = p + 1; j < length; j++)
                d[j] = (suffix >> (2 * (j - p - 1))) & 3;
            out.push_back(d);
        }
    return out;
}
void restrict_rows(Equations &basis, const Matrix &M, const Direction &d) {
    int pivot = 0;
    while (!d[pivot])
        pivot++;
    for (int j = 0; j < (int)d.size(); j++)
        if (j != pivot)
            for (int k = 0; k < side; k++) {
                F4 f = times(M[pivot * side + k], d[j]);
                add(f.a, M[j * side + k].a);
                add(f.b, M[j * side + k].b);
                basis.insert(f.a);
                basis.insert(f.b);
                if (basis.rank == parameters)
                    return;
            }
}
int evaluate(const Small &a, const Small &t) {
    Word res = 0;
    for (int j = 0; j < small_words; j++)
        res ^= a[j] & t[j];
    return __builtin_parityl(res);
}
int scalar(const F4 &v, const Small &t) { return evaluate(v.a, t) + 2 * evaluate(v.b, t); }
int gf4product(int a, int b) {
    static const int table[4][4] = {{0, 0, 0, 0}, {0, 1, 2, 3}, {0, 2, 3, 1}, {0, 3, 1, 2}};
    return table[a][b];
}
Word rank_one(const Matrix &M, const Small &t) {
    // For H=v*v^*, a nonzero diagonal is 1. Its corresponding column
    // gives v up to a unit scalar, and direct comparison checks all entries.
    int i = 0;
    while (i < side && !scalar(M[i * side + i], t))
        i++;
    if (i == side)
        return 0;
    std::array<int, side> v{};
    Word mask = 0;
    for (int k = 0; k < side; k++) {
        v[k] = scalar(M[k * side + i], t);
        mask |= Word(v[k]) << (2 * k);
    }
    for (int k = 0; k < side; k++)
        for (int j = 0; j <= k; j++) {
            int b = v[j] ^ (v[j] >> 1);
            if (scalar(M[k * side + j], t) != gf4product(v[k], b))
                return 0;
        }
    return mask;
}
GF2X norm_at(Word packed, const ExtensionElement &x, const GF2XModulus &f) {
    ExtensionElement v{};
    for (int i = degree; i >= 0; i--) {
        v = multiply(v, x, f);
        if ((packed >> (2 * i)) & 1)
            v.a += 1;
        if ((packed >> (2 * i + 1)) & 1)
            v.b += 1;
    }
    return SqrMod(v.a + v.b, f) + MulMod(v.a, v.b, f);
}
using Constraints = std::array<Small, 2 * side>;
Constraints row_constraint(const Matrix &M, int pivot, int row, int scalar) {
    Constraints items{};
    for (int k = 0; k < side; k++) {
        F4 f = times(M[pivot * side + k], scalar);
        add(f.a, M[row * side + k].a);
        add(f.b, M[row * side + k].b);
        items[2 * k] = f.a;
        items[2 * k + 1] = f.b;
    }
    return items;
}
int inspect(const std::vector<Dependency> &kernel, const GF2X &r, const ExtensionElement &x,
            const GF2XModulus &f, int index, long &singular, int &maximum,
            const std::vector<GF2X> &columns, bool two_sided) {
    if ((int)kernel.size() != parameters)
        throw std::runtime_error("global kernel dimension");
    Matrix a = matrix(kernel, 0), b = matrix(kernel, dimension);
    int hits = 0;
    auto finish = [&](const Equations &both) {
        singular++;
        maximum = std::max(maximum, parameters - both.rank);
        if (parameters - both.rank > 15)
            throw std::runtime_error("large restricted kernel");
        auto basis = both.nullspace();
        for (int mask = 1; mask < (1 << (int)basis.size()); mask++) {
            Small t{};
            for (int j = 0; j < (int)basis.size(); j++)
                if (mask >> j & 1)
                    add(t, basis[j]);
            Word g = rank_one(a, t), h = rank_one(b, t);
            if (g && (!two_sided || h)) {
                GF2X denom;
                for (int d = 0; d < dimension; d++) {
                    Word parity = 0;
                    for (int k = 0; k < parameters; k++)
                        if (bit(t, k))
                            parity ^= kernel[k][(dimension + d) / 64] >> ((dimension + d) % 64);
                    if (parity & 1)
                        denom += columns[d];
                }
                if (IsZero(denom) || norm_at(g, x, f) != MulMod(r, denom, f) ||
                    (h && norm_at(h, x, f) != denom))
                    throw std::runtime_error("failed one-sided reconstruction");
                hits++;
#pragma omp critical
                std::cout << "hit " << index << " " << g << " " << h << "\n";
            }
        }
    };
    if (two_sided) {
        const auto right = directions(degree == 25 ? 2 : 3);
        for (const auto &numerator : directions(degree == 25 ? 3 : 4)) {
            Equations first;
            restrict_rows(first, a, numerator);
            for (const auto &denominator : right) {
                Equations combined = first;
                restrict_rows(combined, b, denominator);
                if (combined.rank != parameters)
                    finish(combined);
            }
        }
        return hits;
    }
    // The first L rows of a nonzero rank-one matrix point in a single
    // projective direction, including the case of L identically zero rows.
    constexpr int L = degree == 25 ? 4 : 6;
    constexpr int prefix = L - 2;
    auto prefix_dirs = directions(prefix);
    for (const auto &d : prefix_dirs) {
        Equations first;
        restrict_rows(first, a, d);
        if (first.rank == parameters)
            continue;
        int pivot = 0;
        while (!d[pivot])
            pivot++;
        // Reduce the remaining row forms once modulo the prefix. Their ranks
        // in this quotient add to the prefix rank. Rebuild every nonzero
        // intersection in the original kernel before testing any matrices.
        Small used{};
        for (int i = 0; i < parameters; i++)
            if (bit(first.pivots[i], i))
                used[i / 64] |= 1UL << (i % 64);
        Matrix reduced{};
        for (int row : {pivot, prefix, prefix + 1})
            for (int k = 0; k < side; k++) {
                auto v = a[row * side + k];
                reduced[row * side + k] = {first.reduce(v.a, used), first.reduce(v.b, used)};
            }
        const int missing = parameters - first.rank;
        for (int c = 0; c < 4; c++) {
            Equations middle;
            for (const auto &q : row_constraint(reduced, pivot, prefix, c))
                middle.insert(q);
            if (middle.rank == missing)
                continue;
            for (int e = 0; e < 4; e++) {
                Equations last = middle;
                for (const auto &q : row_constraint(reduced, pivot, prefix + 1, e)) {
                    last.insert(q);
                    if (last.rank == missing)
                        break;
                }
                if (last.rank == missing)
                    continue;
                Equations full = first;
                for (const auto &q : row_constraint(a, pivot, prefix, c))
                    full.insert(q);
                for (const auto &q : row_constraint(a, pivot, prefix + 1, e))
                    full.insert(q);
                if (full.rank != first.rank + last.rank)
                    throw std::runtime_error("projected row rank");
                finish(full);
            }
        }
    }
    // Directions whose first L-2 coordinates vanish have no earlier pivot.
    for (const auto &d : directions(L))
        if (std::all_of(d.begin(), d.begin() + prefix, [](int q) { return !q; })) {
            Equations full;
            restrict_rows(full, a, d);
            if (full.rank < parameters)
                finish(full);
        }
    return hits;
}
} // namespace
int main(int argc, char **argv) {
    bool two_sided = argc == 2 && std::string(argv[1]) == "--two-sided";
    if (argc != 1 && !two_sided)
        throw std::invalid_argument("unknown cover mode");
    GF2XModulus f(read_element());
    ExtensionElement x{read_element(), read_element()};
    auto columns = hermitian_columns(x, f);
    ColumnBasis fixed;
    Dependency rel;
    for (int i = 0; i < dimension; i++)
        if (!fixed.insert(columns[i], i, true, rel))
            throw std::runtime_error("fixed block rank");
    int nr, nc;
    if (!(std::cin >> nr >> nc) || nr < 1 || nc < 1 || nc > n)
        throw std::runtime_error("input target count");
    std::vector<GF2X> targets;
    for (int i = 0; i < nr; i++) {
        auto r = read_element();
        for (int j = 0; j < nc; j++) {
            targets.push_back(r);
            SqrMod(r, r, f);
        }
    }
    targets.push_back(read_element());
    // The original control has rank one on both sides. A second control has
    // a rank-two denominator, exercising the full one-sided statement.
    const Word top = Word(1) << (2 * degree);
    const GF2X numerator = norm_at(top | 5UL, x, f);
    const GF2X denominator = norm_at(top | 18UL, x, f) + norm_at((1UL << 14) | 9UL, x, f);
    if (IsZero(denominator))
        throw std::runtime_error("zero control denominator");
    targets.push_back(MulMod(numerator, InvMod(denominator, f.val()), f));
    long singular = 0, hits = 0, controls = 0;
    int maximum = 0;
    double st = omp_get_wtime();
#pragma omp parallel reduction(+ : singular, hits, controls) reduction(max : maximum)
    {
        auto basis = fixed;
        GF2XModulus local(f.val());
#pragma omp for schedule(dynamic, 2)
        for (int t = 0; t < (int)targets.size(); t++) {
            basis.next_target();
            std::vector<Dependency> kernel;
            for (int i = 0; i < dimension; i++) {
                Dependency r;
                if (!basis.insert(MulMod(targets[t], columns[i], local), dimension + i, false, r))
                    kernel.push_back(r);
            }
            int h = inspect(kernel, targets[t], x, local, t, singular, maximum, columns, two_sided);
            if (t >= nr * nc)
                controls += h;
            else
                hits += h;
        }
    }
    std::cout << "summary " << degree << " " << nr << " " << nc << " " << singular << " " << maximum
              << " " << hits << " " << controls << " seconds " << omp_get_wtime() - st << std::endl;
    return controls == 0;
}
