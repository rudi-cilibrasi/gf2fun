// Optional NTL power replay for check_large_cofactor_pentanomials.py.
// Build with c++ -O3 -std=c++17 check_large_cofactor_pentanomials.cpp -lntl -lgmp.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    long n, a, b, c, count;
    if (!(std::cin >> n >> a >> b >> c >> count) ||
        !(0 < a && a < b && b < c && c < n && n < 1000000 && count >= 2))
        throw std::invalid_argument("bad pentanomial or test count");
    NTL::GF2X f;
    for (long i : {0L, a, b, c, n}) NTL::SetCoeff(f, i);
    const NTL::GF2XModulus field(f);
    const auto order = NTL::power2_ZZ(n)-1;
    std::vector<unsigned char> raw((n+7)/8);
    NTL::ZZ remaining = order;
    for (long i=0; i<count; ++i) {
        NTL::ZZ p;
        if (i==count-1) p = remaining;
        else if (!(std::cin >> p)) throw std::invalid_argument("missing divisor");
        if (p<1 || (p==1)!=(i==0) || remaining%p!=0)
            throw std::invalid_argument("invalid order divisor");
        remaining /= p;
        auto value = NTL::PowerXMod(order/p, field);
        if (NTL::IsOne(value)!=(i==0))
            throw std::runtime_error("order test failed");
        NTL::BytesFromGF2X(raw.data(), value, raw.size());
        std::cout.write(reinterpret_cast<const char*>(raw.data()), raw.size());
    }
    return std::cout ? 0 : 1;
}
