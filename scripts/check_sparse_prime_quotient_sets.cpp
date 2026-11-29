// Build with c++ -O3 -std=c++17 check_sparse_prime_quotient_sets.cpp -lntl -lgmp.
// The Python driver supplies the degrees, taps, order factors and place masks.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using namespace NTL;

GF2X polynomial(unsigned int mask) {
    GF2X f;
    for (unsigned int i = 0; mask; ++i, mask >>= 1)
        if (mask & 1) SetCoeff(f, i);
    return f;
}

// Return zero unless divisor divides dividend as a binary polynomial.
unsigned int exact_quotient(unsigned int dividend, unsigned int divisor) {
    const int leading = __builtin_clz(divisor);
    unsigned int quotient = 0;
    while (dividend && __builtin_clz(dividend) <= leading) {
        int shift = leading - __builtin_clz(dividend);
        dividend ^= divisor << shift;
        quotient |= 1u << shift;
    }
    return dividend ? 0 : quotient;
}

long separating_traces(const std::vector<GF2X>& signed_seeds, const GF2XModulus& F) {
    std::vector<GF2X> squares, powers = signed_seeds;
    std::vector<std::vector<int>> groups(1);
    for (size_t i = 0; i < signed_seeds.size(); ++i) {
        squares.push_back(SqrMod(signed_seeds[i], F));
        groups.front().push_back(i);
    }
    long tested = 0;
    while (!groups.empty()) {
        if (++tested > 128) throw std::runtime_error("trace signatures still coincide");
        std::vector<std::vector<int>> remaining;
        for (const auto& group : groups) {
            std::vector<int> classes[2];
            for (int i : group) {
                if (tested > 1) powers[i] = MulMod(powers[i], squares[i], F);
                classes[IsOne(TraceMod(powers[i], F))].push_back(i);
            }
            for (auto& part : classes)
                if (part.size() > 1) remaining.push_back(std::move(part));
        }
        groups = std::move(remaining);
    }
    return tested;
}

int main() {
    long n, a, b, c, height, prime_count, seed_count;
    if (!(std::cin >> n >> a >> b >> c >> height >> prime_count >> seed_count)
        || !(0 < a && a < b && b < c && c < n)
        || height < 1 || height > 12 || n <= 2*height || prime_count < 1 || seed_count < 1)
        throw std::runtime_error("invalid input header");
    std::vector<ZZ> small(prime_count);
    ZZ cofactor(1);
    for (ZZ& p : small) {
        if (!(std::cin >> p) || p <= 2) throw std::runtime_error("invalid factor");
        cofactor *= p;
    }
    const unsigned int limit = 1u << (height+1);
    std::vector<unsigned int> masks(seed_count);
    for (auto& t : masks)
        if (!(std::cin >> t) || t >= limit || !(t & 0xaaaaaaaau))
            throw std::runtime_error("invalid seed mask");
    const ZZ order = power2_ZZ(n)-1;
    if (order % cofactor != 0) throw std::runtime_error("incorrect factorization");
    const ZZ large = order/cofactor;
    GF2X f;
    for (long e : {0L, a, b, c, n}) SetCoeff(f, e);
    const GF2XModulus F(f);
    const GF2X x = polynomial(2);
    GF2X frobenius = x;
    for (long i = 0; i < n; ++i) SqrMod(frobenius, frobenius, F);
    if (frobenius != x) throw std::runtime_error("full Frobenius identity failed");

    std::vector<unsigned int> irreducibles;
    std::vector<std::vector<GF2X>> projections(prime_count+1, std::vector<GF2X>(limit));
    for (auto& bank : projections) set(bank[1]);
    for (unsigned int t = 2; t < limit; ++t) {
        unsigned int factor = 0, quotient = 0;
        for (unsigned int p : irreducibles) {
            quotient = exact_quotient(t, p);
            if (quotient) { factor = p; break; }
        }
        if (factor) {
            for (auto& bank : projections) bank[t] = MulMod(bank[factor], bank[quotient], F);
        } else {
            irreducibles.push_back(t);
            const GF2X base = polynomial(t), projected = PowerMod(base, large, F);
            for (long j = 0; j < prime_count; ++j)
                projections[j][t] = PowerMod(projected, cofactor/small[j], F);
            projections.back()[t] = PowerMod(base, cofactor, F);
        }
    }

    std::cout << irreducibles.size() << ' ' << 2*masks.size() << '\n';
    for (const auto& bank : projections) {
        std::set<std::vector<unsigned char>> residues;
        for (unsigned int t = 1; t < limit; ++t) {
            std::vector<unsigned char> bits((n+7)/8);
            BytesFromGF2X(bits.data(), bank[t], bits.size());
            residues.insert(std::move(bits));
        }
        std::vector<GF2X> signed_seeds;
        for (unsigned int t : masks) {
            if (IsZero(bank[t]) || IsOne(bank[t])) throw std::runtime_error("imprimitive seed");
            signed_seeds.push_back(bank[t]);
            signed_seeds.push_back(InvMod(bank[t], f));
        }
        std::cout << residues.size() << ' ' << weight(bank[2]) << ' '
                  << separating_traces(signed_seeds, F) << '\n';
    }
}
