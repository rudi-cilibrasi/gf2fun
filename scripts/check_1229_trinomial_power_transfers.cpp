// Compare cofactor projections of small trinomial-factor powers with sparse-root powers.
#include "compare_sparse_powers_1229.hpp"

namespace {
using namespace sparse_comparison_1229;
GF2X factor_projection(int top, int tap, const ZZ& exponent) {
    GF2X trinomial(top, 1);
    SetCoeff(trinomial, tap); SetCoeff(trinomial, 0);
    GF2X x;
    SetX(x);
    GF2X xq = x;
    GF2XModulus field(trinomial);
    for (int i = 0; i < degree; ++i) SqrMod(xq, xq, field);
    const GF2X factor = GCD(trinomial, xq+x);
    if (deg(factor) != degree || !IterIrredTest(factor))
        throw std::runtime_error("invalid degree-1229 trinomial factor");
    GF2XModulus residue(factor);
    const GF2X value = PowerXMod(exponent, residue);
    const GF2X projected = MinPolyMod(value, residue);
    if (!IsZero(CompMod(projected, value, residue)))
        throw std::runtime_error("invalid projected minimal polynomial");
    return projected;
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) throw std::runtime_error("usage: scanner sparse.poly [signature-directory]");
    const auto sparse = read_records(argv[1], sparse_rows);
    ZZ exponent;
    std::cin >> exponent;
    std::vector<std::pair<int,int>> inputs;
    int top, tap;
    while (std::cin >> top >> tap) inputs.emplace_back(top,tap);
    if (!std::cin.eof() || inputs.size()!=539) throw std::runtime_error("incomplete trinomial inputs");
    std::vector<GF2X> projected(inputs.size()+1);
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<inputs.size();++i)
        projected[i]=factor_projection(inputs[i].first,inputs[i].second,exponent);
    compare<32767>(sparse,projected,argc==3 ? argv[2] : nullptr);
}
