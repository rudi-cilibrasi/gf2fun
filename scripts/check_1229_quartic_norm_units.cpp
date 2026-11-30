// A polynomial-basis replay of the two coordinate norms and the order projections.
// Build with a C++17 compiler, NTL and GMP.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

namespace {
constexpr long n = 1229;

GF2X decode(const std::string& digits) {
    GF2X result;
    for (size_t j = 0; j < digits.size(); ++j) {
        const char c = digits[digits.size()-1-j];
        const int value = c >= '0' && c <= '9' ? c-'0' :
                          c >= 'a' && c <= 'f' ? c-'a'+10 : -1;
        if (value < 0) throw std::runtime_error("invalid hexadecimal coefficient mask");
        for (int i = 0; i < 4; ++i)
            if ((value >> i) & 1) SetCoeff(result, 4*j+i);
    }
    return result;
}

void check_equation(const GF2E& r, const GF2E& u) {
    // In increasing powers of U, each string encodes a polynomial in X over F8.
    const std::array<std::string,5> coefficients{"00001","001626","064544","226345","0001"};
    GF2EX equation, z;
    SetX(z);
    for (auto it = coefficients.rbegin(); it != coefficients.rend(); ++it) {
        GF2EX value;
        for (auto digit = it->rbegin(); digit != it->rend(); ++digit) {
            value *= r;
            for (int i = 0; i < 3; ++i)
                if (((*digit-'0') >> i) & 1) SetCoeff(value,i,coeff(value,i)+1);
        }
        equation = equation*u + value;
    }
    if (deg(GCD(equation, power(z,3)+z+1)) != 1)
        throw std::runtime_error("missing or ambiguous F8 embedding for the two coordinates");
}

void check(const std::array<long,3>& taps, const std::string& mask, const std::vector<ZZ>& primes) {
    const GF2X modulus = decode(mask);
    if (deg(modulus) != 12*n || !IterIrredTest(modulus))
        throw std::runtime_error("incorrect degree-14748 field");
    GF2E::init(modulus);
    const ZZ q = power2_ZZ(n), order = power(q,12)-1;
    const GF2E u = to_GF2E(GF2X(1,1));
    const GF2XModulus field(modulus);
    const auto power_u = [&](const ZZ& e) { return to_GF2E(PowerXMod(e,field)); };
    const GF2E r = power_u(order/(power(q,3)-1));
    GF2E value = power(r,n)+1;
    for (long tap : taps) value += power(r,tap);
    if (!IsZero(value) || !IsOne(power(r,q-1)) || IsOne(r))
        throw std::runtime_error("coordinate norm misses the sparse root");
    check_equation(r,u);
    const GF2E v = power_u(order/(power(q,4)-1));
    if (power(v,(q+1)*(q*q+1)) != power(r,3))
        throw std::runtime_error("incorrect quartic norm");
    long constant_order = 585;
    const GF2E w = power_u(order/4095);
    if (!IsOne(power(w,constant_order))) throw std::runtime_error("incorrect constant norm");
    for (long p : {3,5,13})
        while (constant_order%p == 0 && IsOne(power(w,constant_order/p))) constant_order /= p;
    std::cout << constant_order;
    // N(L/F_{q^4}) preserves the prime-index tests by transitivity of powers.
    for (const auto& p : primes) {
        if (p <= 1 || order%p != 0) throw std::runtime_error("invalid order divisor");
        std::cout << ' ' << IsOne(power_u(order/p));
    }
    std::cout << '\n';
}
}

int main() {
    int count;
    if (!(std::cin >> count) || count < 1) return 1;
    std::vector<ZZ> primes(count);
    for (auto& p : primes) if (!(std::cin >> p)) return 1;
    std::array<long,3> taps;
    std::string mask;
    while (std::cin >> taps[0]) {
        if (!(std::cin >> taps[1] >> taps[2] >> mask)) return 1;
        check(taps,mask,primes);
    }
    return !std::cin.eof();
}
