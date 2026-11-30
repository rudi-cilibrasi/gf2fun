// Project three binary projective images to the unresolved cofactor subgroup.
// The output is in sparse atlas row order, with the three charts consecutive.
#include "projected_power_traces_1229.hpp"
#include <NTL/ZZ.h>
#include <iostream>

using namespace projected_power_traces_1229;

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("expected sparse coordinates and output file");
    ZZ modulus, exponent;
    if (!(std::cin >> modulus >> exponent) || NumBits(modulus) != degree + 1
        || exponent <= 1 || (power2_ZZ(degree)-1)%exponent != 0)
        throw std::invalid_argument("invalid field or projection exponent");
    GF2X f;
    for (long i = 0; i < NumBits(modulus); ++i)
        if (bit(modulus,i)) SetCoeff(f,i);
    const GF2XModulus field(f);
    const auto roots = read_records(argv[1],319583);
    std::vector<Record> result(3*roots.size());
    #pragma omp parallel for schedule(dynamic,16)
    for (size_t i = 0; i < roots.size(); ++i) {
        const GF2X r = GF2XFromBytes(roots[i].data(),roots[i].size());
        const GF2X a = PowerMod(r,exponent,field), b = PowerMod(r+1,exponent,field);
        const std::array<GF2X,3> charts{a,b,MulMod(b,InvMod(a,field),field)};
        for (size_t j = 0; j < charts.size(); ++j) {
            const GF2X poly = MinPolyMod(charts[j],field);
            if (deg(poly) != degree) throw std::runtime_error("short projected orbit");
            auto& row = result[3*i+j];
            BytesFromGF2X(row.data(),poly,row.size());
        }
    }
    std::ofstream output(argv[2],std::ios::binary);
    output.write(reinterpret_cast<const char*>(result.data()),result.size()*sizeof(Record));
    output.close();
    if (!output) throw std::runtime_error("cannot write projected polynomials");
    std::cerr << result.size() << " projective minimal polynomials\n";
}
