// Compute relations of bidegree (34,34) between a quintic-model coordinate and its conjugate.
// Each input line gives the base-four coefficient masks A and B of one q=256 model.
#include <NTL/GF2XFactoring.h>
#include <NTL/mat_GF2.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace NTL;
constexpr int n = 1229;
constexpr int d = 34;
constexpr int columns = (d + 1) * (d + 1);

struct Result {
    int rank;
    std::string relation;
};

Result relations(int a, int b) {
    GF2X x, p0, p1;
    SetX(x);
    for (int j = 0; j <= 5; ++j) {
        for (int k = 0; k <= 1; ++k) {
            int c = ((k ? b : a) >> (2*j)) & 3;
            if (c & 1) SetCoeff(p0, 256*j + k);
            if (c & 2) SetCoeff(p1, 256*j + k);
        }
    }
    // Parent p0 + omega*p1 has this binary coefficient norm.
    GF2X norm = sqr(p0) + p0*p1 + sqr(p1);
    GF2XModulus parent(norm);
    GF2X h = x;
    for (int i = 0; i < 2*n; ++i) SqrMod(h, h, parent);
    h = GCD(h + x, norm);
    GF2X f = h / GCD(h, sqr(sqr(x)) + x);
    if (deg(f) != 2*n || !IterIrredTest(f))
        throw std::runtime_error("model lacks its irreducible degree-2458 factor");
    GF2XModulus field(f);
    GF2X omega = MulMod(p0 % f, InvMod(p1 % f, f), field);
    if (!IsZero((sqr(omega) + omega + 1) % f))
        throw std::runtime_error("incorrect constant-field embedding");

    GF2X conjugate = x;
    for (int i = 0; i < n; ++i) SqrMod(conjugate, conjugate, field);
    mat_GF2 values;
    values.SetDims(2*columns, 2*n);
    GF2X power(0, 1);
    int row = 0;
    for (int j = 0; j <= d; ++j) {
        GF2X v = power;
        GF2X wv = MulMod(omega, power, field);
        for (int i = 0; i <= d; ++i) {
            VectorCopy(values[row++], v, 2*n);
            VectorCopy(values[row++], wv, 2*n);
            MulByXMod(v, v, field);
            MulByXMod(wv, wv, field);
        }
        MulMod(power, power, conjugate, field);
    }
    // NTL returns the left kernel. Two binary rows correspond to one F4 relation.
    mat_GF2 ker;
    kernel(ker, values);
    Result result{int(values.NumRows() - ker.NumRows()), {}};
    if (ker.NumRows()) {
        if (ker.NumRows() != 2 || !IsZero(ker * values))
            throw std::runtime_error("unexpected or invalid coefficient kernel");
        for (int i = 0; i < columns; ++i)
            result.relation += '0' + IsOne(ker[0][2*i]) + 2*IsOne(ker[0][2*i + 1]);
    }
    return result;
}
}

int main() {
    std::vector<std::pair<int,int>> models;
    int a, b;
    while (std::cin >> a >> b) models.emplace_back(a, b);
    if (!std::cin.eof() || models.size() != 31)
        throw std::runtime_error("expected all 31 model pairs");
    std::vector<Result> results(models.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < models.size(); ++i)
        results[i] = relations(models[i].first, models[i].second);
    for (size_t i = 0; i < models.size(); ++i)
        std::cout << models[i].first << ' ' << models[i].second << ' '
                  << results[i].rank << ' ' << results[i].relation << '\n';
}
