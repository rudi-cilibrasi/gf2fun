// Emit canonical minimal polynomials for the projections requested by the Python driver.
#include "power_traces_1229.hpp"
#include "signed_digits_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

namespace {
using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;
using sparse_traces_1229::Taps;
constexpr int n = signed_digits_1229::n;
using Record = std::array<unsigned char,(n+8)/8>;

Record orbit(const GF2X& point, const GF2XModulus& field) {
    auto f = NTL::IrredPolyMod(point, field);
    auto reciprocal = NTL::reverse(f, NTL::deg(f));
    long first_difference = NTL::deg(f + reciprocal);
    if (first_difference >= 0 && NTL::IsOne(NTL::coeff(f, first_difference))) f = reciprocal;
    Record bytes;
    NTL::BytesFromGF2X(bytes.data(), f, bytes.size());
    return bytes;
}

// Emit complete records in input order while bounding memory independently of the census size.
template <std::size_t Columns, class Calculate>
void emit(long count, Calculate calculate) {
    constexpr int chunk = 8192;
    for (long first = 0; first < count; first += chunk) {
        const long size = std::min<long>(count-first, chunk);
        std::vector<std::array<Record, Columns>> records(size);
        #pragma omp parallel for schedule(dynamic,32)
        for (long i = 0; i < size; ++i) records[i] = calculate(first+i);
        for (const auto& row : records)
            for (const auto& bytes : row)
                std::cout.write(reinterpret_cast<const char*>(bytes.data()), bytes.size());
    }
}

bool census(const ZZ& known, long p, long q) {
    long count;
    if (!(std::cin >> count) || count < 1) return false;
    std::vector<Taps> supports(count);
    for (auto& t : supports) {
        if (!(std::cin >> t[0] >> t[1] >> t[2])) return false;
        if (!(0 < t[0] && t[0] < t[1] && t[1] < t[2] && t[2] < n)) return false;
    }
    const ZZ exponent = (NTL::power2_ZZ(n)-1)/(NTL::to_ZZ(p)*q);
    emit<4>(count, [&](long i) {
        const GF2XModulus field(sparse_traces_1229::pentanomial(supports[i]));
        const auto u = NTL::PowerXMod(exponent, field);
        return std::array<Record,4>{orbit(u,field), orbit(NTL::PowerMod(u,q,field),field),
                                    orbit(NTL::PowerMod(u,p,field),field), orbit(NTL::PowerXMod(known,field),field)};
    });
    return true;
}

std::vector<long> small_representatives(long prime) {
    std::vector<bool> used(prime);
    std::vector<long> reps;
    for (long a = 1; a < prime; ++a) {
        if (used[a]) continue;
        reps.push_back(a);
        long b = a;
        do {
            used[b] = used[prime-b] = true;
            b = 2*b % prime;
        } while (b != a);
    }
    return reps;
}

bool small_atlas(long p, long q) {
    ZZ mask;
    if (!(std::cin >> mask) || NTL::NumBits(mask) != n+1) return false;
    GF2X modulus;
    for (int j = 0; j <= n; ++j) if (NTL::bit(mask,j)) NTL::SetCoeff(modulus,j);
    const GF2XModulus field(modulus);
    const ZZ group = NTL::power2_ZZ(n)-1;
    const auto base_p = NTL::PowerXMod(group/p,field);
    const auto base_q = NTL::PowerXMod(group/q,field);
    const auto reps_p = small_representatives(p);
    const auto reps_q = small_representatives(q);
    std::vector<GF2X> points_p, points_q(q);
    for (long a : reps_p) points_p.push_back(NTL::PowerMod(base_p,a,field));
    points_q[0] = NTL::to_GF2X(1);
    for (long b = 1; b < q; ++b) NTL::MulMod(points_q[b],points_q[b-1],base_q,field);
    const long mixed = q * long(reps_p.size());
    emit<1>(mixed+1+reps_q.size(), [&](long i) {
        if (i < mixed) return std::array<Record,1>{orbit(NTL::MulMod(points_p[i/q],points_q[i%q],field),field)};
        const auto b = i == mixed ? 0 : reps_q[i-mixed-1];
        return std::array<Record,1>{orbit(points_q[b],field)};
    });
    return true;
}

bool transfers(const ZZ& known, int digits) {
    ZZ mask;
    if (!(std::cin >> mask) || NTL::NumBits(mask) != n+1 || (digits != 2 && digits != 3)) return false;
    GF2X modulus;
    for (int j = 0; j <= n; ++j) if (NTL::bit(mask,j)) NTL::SetCoeff(modulus,j);
    const GF2XModulus field(modulus);
    const auto h = NTL::PowerXMod(known,field);
    const ZZ cofactor = (NTL::power2_ZZ(n)-1)/known;
    const auto rows = signed_digits_1229::representatives(digits);
    // Each denominator must be invertible on the subgroup of order C.
    std::vector<ZZ> inverses(rows.size());
    for (std::size_t i = 0; i < rows.size(); ++i) {
        auto [a,b,s,t] = rows[i];
        const ZZ exponent = 1 + s*NTL::power2_ZZ(a) + t*NTL::power2_ZZ(b);
        if (NTL::InvModStatus(inverses[i], exponent % cofactor, cofactor)) return false;
    }
    std::array<GF2X,n> positive, negative;
    positive[0] = h;
    negative[0] = NTL::InvMod(h,modulus);
    for (int j = 1; j < n; ++j) {
        NTL::SqrMod(positive[j],positive[j-1],field);
        NTL::SqrMod(negative[j],negative[j-1],field);
    }
    constexpr int width = 10;
    const int windows = (NTL::NumBits(cofactor)+width-1)/width;
    std::vector<std::vector<GF2X>> table(windows, std::vector<GF2X>(1<<width));
    for (int j = 0; j < windows; ++j) {
        table[j][0] = NTL::to_GF2X(1);
        for (int k = 1; k < (1<<width); ++k)
            NTL::MulMod(table[j][k],table[j][k-1],positive[width*j],field);
    }
    emit<2>(rows.size(), [&](long i) {
        auto [a,b,s,t] = rows[i];
        GF2X forward = h;
        if (s) NTL::MulMod(forward,forward,(s>0 ? positive : negative)[a],field);
        if (t) NTL::MulMod(forward,forward,(t>0 ? positive : negative)[b],field);
        GF2X inverse = NTL::to_GF2X(1);
        ZZ residue = inverses[i];
        for (int j = 0; j < windows; ++j) {
            long digit = NTL::trunc_long(residue,width);
            if (digit) NTL::MulMod(inverse,inverse,table[j][digit],field);
            residue >>= width;
        }
        return std::array<Record,2>{orbit(forward,field),orbit(inverse,field)};
    });
    return true;
}
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    ZZ known;
    long p,q;
    if (!(std::cin >> known >> p >> q) || p < 2 || q < 2 || known <= 0) return 1;
    const ZZ group = NTL::power2_ZZ(n)-1;
    if (group % known != 0 || known % (NTL::to_ZZ(p)*q) != 0) return 1;
    const std::string mode(argv[1]);
    bool ok = false;
    if (mode == "census") ok = census(known,p,q);
    if (mode == "atlas") ok = small_atlas(p,q);
    if (mode == "powers2" || mode == "powers3") ok = transfers(known,mode.back()-'0');
    return ok && std::cout ? 0 : 1;
}
