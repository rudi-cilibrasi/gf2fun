// Exact Hermitian norm-quotient test. Input comes from check_1229_hermitian_relations.py.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using NTL::GF2X;
using NTL::GF2XModulus;
constexpr int n = 1229;
#ifdef GF2FUN_HERMITIAN_BASIS_DEGREE
constexpr int degree = GF2FUN_HERMITIAN_BASIS_DEGREE;
#else
constexpr int degree = 24;
#endif
constexpr int dimension = (degree + 1) * (degree + 1);
constexpr int parameters = 2 * dimension - n;
constexpr int monomials = parameters * (parameters + 1) / 2;
using Word = unsigned long;
static_assert(sizeof(Word) == 8);
using Row = std::array<Word, (n + 63) / 64>;
using Dependency = std::array<Word, (2 * dimension + 63) / 64>;
using Quadratic = std::array<Word, (monomials + 63) / 64>;

GF2X read_element() {
    NTL::ZZ z;
    if (!(std::cin >> z) || z < 0 || NTL::NumBits(z) > n + 1)
        throw std::invalid_argument("invalid binary polynomial");
    std::array<unsigned char, (n + 8) / 8> bytes{};
    NTL::BytesFromZZ(bytes.data(), z, bytes.size());
    return NTL::GF2XFromBytes(bytes.data(), bytes.size());
}

struct ExtensionElement { GF2X a, b; };  // a + b*omega, omega^2 = omega+1

ExtensionElement multiply(const ExtensionElement& x, const ExtensionElement& y,
                          const GF2XModulus& field) {
    auto a = MulMod(x.a, y.a, field);
    auto b = MulMod(x.b, y.b, field);
    auto sum = MulMod(x.a + x.b, y.a + y.b, field);
    return {a + b, sum + a};
}

std::vector<GF2X> hermitian_columns(const ExtensionElement& x, const GF2XModulus& field) {
    std::vector<ExtensionElement> powers{{GF2X(1), GF2X()}};
    for (int i = 1; i <= degree; ++i) powers.push_back(multiply(powers.back(), x, field));
    std::vector<GF2X> columns;
    for (int i = 0; i <= degree; ++i) {
        const auto& a = powers[i];
        columns.push_back(SqrMod(a.a + a.b, field) + MulMod(a.a, a.b, field));
        for (int j = 0; j < i; ++j) {
            const auto& b = powers[j];
            auto product = multiply(a, {b.a + b.b, b.b}, field);
            columns.push_back(product.b);             // trace(X^i * conjugate(X^j))
            columns.push_back(product.a + product.b); // trace(omega * X^i * conjugate(X^j))
        }
    }
    return columns;
}

// Preserve the first, fixed block across targets. Track a dependence for each
// column that reduces to zero, giving a basis with explicit Hermitian coordinates.
class ColumnBasis {
    std::array<Row, n> basis{};
    std::array<Dependency, n> combinations{};
    std::array<int, n> active{};
    int generation = 1;
public:
    void next_target() { ++generation; }

    bool insert(const GF2X& value, int index, bool fixed, Dependency& combination) {
        Row row{};
        for (long j = 0; j < value.xrep.length(); ++j) row[j] = value.xrep[j];
        combination = {};
        combination[index / 64] = Word(1) << (index % 64);
        for (int w = row.size() - 1; w >= 0; --w) {
            while (row[w]) {
                int pivot = 64*w + 63 - __builtin_clzl(row[w]);
                if (active[pivot] != generation && active[pivot] != -1) {
                    active[pivot] = fixed ? -1 : generation;
                    basis[pivot] = row;
                    combinations[pivot] = combination;
                    return true;
                }
                for (int j = 0; j <= w; ++j) row[j] ^= basis[pivot][j];
                for (size_t j = 0; j < combination.size(); ++j)
                    combination[j] ^= combinations[pivot][j];
            }
        }
        return false;
    }
};

}  // namespace

#ifndef GF2FUN_HERMITIAN_BASIS_DEGREE
namespace {
void toggle(Quadratic& row, int i) { row[i / 64] ^= Word(1) << (i % 64); }

// Add the product of two linear forms on Boolean parameters, reducing z_i^2=z_i.
void add_product(Quadratic& row, Word a, Word b) {
    row[0] ^= a & b;
    for (int i = 1; i < parameters; ++i) {
        Word terms = (((a >> i & 1) ? b : 0) ^ ((b >> i & 1) ? a : 0)) & ((Word(1) << i) - 1);
        while (terms) {
            int j = __builtin_ctzl(terms);
            toggle(row, parameters + i*(i-1)/2 + j);
            terms &= terms - 1;
        }
    }
}

int principal_minor_rank(const std::vector<Dependency>& kernel) {
    std::array<Quadratic, monomials> pivots{};
    int rank = 0;
    for (int side = 0; side < 2; ++side) {
        std::array<Word, dimension> entries{};
        for (int pos = 0; pos < dimension; ++pos) {
            int i = side * dimension + pos;
            for (int j = 0; j < parameters; ++j)
                entries[pos] |= ((kernel[j][i / 64] >> (i % 64)) & 1) << j;
        }
        for (int i = 1; i <= degree; ++i) {
            for (int j = 0; j < i; ++j) {
                int offset = i*i + 1 + 2*j;
                Word u = entries[offset], v = entries[offset + 1];
                Quadratic row{};
                row[0] = u ^ v;
                add_product(row, u, v);
                add_product(row, entries[i*i], entries[j*j]);
                for (int w = row.size() - 1; w >= 0; --w) {
                    while (row[w]) {
                        int p = 64*w + 63 - __builtin_clzl(row[w]);
                        if (!pivots[p][w]) {
                            pivots[p] = row;
                            ++rank;
                            break;
                        }
                        for (int k = 0; k <= w; ++k) row[k] ^= pivots[p][k];
                    }
                    if (row[w]) break;  // a new pivot was installed
                }
                if (rank == monomials) return rank;
            }
        }
    }
    return rank;
}

bool check_targets(int height, const std::vector<GF2X>& targets, const GF2XModulus& field,
                   const std::vector<GF2X>& columns) {
    const int size = (height + 1)*(height + 1);
    ColumnBasis fixed;
    Dependency combination;
    for (int i = 0; i < size; ++i)
        if (!fixed.insert(columns[i], i, true, combination))
            throw std::runtime_error("dependent Hermitian columns");
    int failures = 0;
    // The last target is the independently constructed norm quotient control.
    const int count = targets.size() - (height == 23);
#pragma omp parallel reduction(+:failures)
    {
        auto basis = fixed;
        GF2XModulus local_field(field.val());
#pragma omp for schedule(dynamic, 2)
        for (int target = 0; target < count; ++target) {
            basis.next_target();
            Dependency relation;
            std::vector<Dependency> kernel;
            for (int i = 0; i < size; ++i) {
                GF2X column = MulMod(targets[target], columns[i], local_field);
                if (!basis.insert(column, size + i, false, relation)) kernel.push_back(relation);
            }
            if (height == 23) {
                failures += !kernel.empty();
            } else if (kernel.size() != parameters) {
                ++failures;
            } else {
                int rank = principal_minor_rank(kernel);
                failures += rank != monomials - (target == count-1);
            }
        }
    }
    std::cout << "height " << height << ", " << count << " targets, "
              << failures << " rank discrepancies\n";
    return failures == 0;
}
}  // namespace

int main() {
    GF2XModulus field(read_element());
    ExtensionElement x{read_element(), read_element()};
    auto columns = hermitian_columns(x, field);
    int roots, conjugates;
    if (!(std::cin >> roots >> conjugates) || roots < 1 || conjugates < 1 || conjugates > n)
        throw std::invalid_argument("invalid target count");
    std::vector<GF2X> targets;
    for (int i = 0; i < roots; ++i) {
        GF2X r = read_element();
        for (int j = 0; j < conjugates; ++j) {
            targets.push_back(r);
            SqrMod(r, r, field);
        }
    }
    targets.push_back(read_element());
    return check_targets(23, targets, field, columns) && check_targets(24, targets, field, columns) ? 0 : 1;
}
#endif
