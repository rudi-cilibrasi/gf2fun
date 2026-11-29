// Compile with c++ -O2 -std=c++17 check_1229_q256_pencil_collisions.cpp -lntl -lgmp.
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

// A root with R(z) in the half field lies in exactly one such binary fibre.
void check_fibres(long half_degree, long expected_total, long expected_direct,
                  const GF2X& a) {
    long total = 0, direct = 0;
    for (long e = 1; e <= half_degree; ++e) {
        if (half_degree % e) continue;
        for (long bits = 1L << e; bits < 2L << e; ++bits) {
            GF2X label;
            for (long i = 0; i <= e; ++i)
                if ((bits >> i) & 1) SetCoeff(label,i);
            if (!IterIrredTest(label)) continue;
            GF2X fibre(0,1);
            for (long j = e; j-- > 0;) {
                fibre *= a;
                if (IsOne(coeff(label,j))) fibre += GF2X(2*(e-j),1);
            }
            auto factors = CanZass(fibre);
            for (long i = 0; i < factors.length(); ++i) {
                if (deg(factors[i].a) != 2*half_degree) continue;
                ++total;
                bool split = true;
                for (long j = 0; j < factors.length(); ++j)
                    if (j != i && half_degree % deg(factors[j].a)) split = false;
                if (split) ++direct;
            }
        }
    }
    if (total != expected_total || direct != expected_direct)
        throw std::runtime_error("unexpected half-field fibre counts");
    std::cout << "Degree " << 2*half_degree << " has " << total
              << " inputs with a half-field image and " << direct
              << " direct reductions from that fibre.\n";
}

int main() {
    const GF2X t(1,1), a = GF2X(6,1) + GF2X(5,1) + GF2X(2,1) + t + 1, b(2,1);
    check_fibres(8,10,1,a);
    check_fibres(16,2080,90,a);
    // R(R(t)) = n/d for R = a/b.
    const GF2X n = power(a,6) + power(a,5)*b + sqr(a)*power(b,4) + a*power(b,5) + power(b,6);
    const GF2X d = sqr(a)*power(b,4);
    if (!IsOne(GCD(n,d))) throw std::runtime_error("uncancelled denominator");
    const long width = 65536, count = deg(n);
    GF2X modulus;
    std::vector<long> plain, shifted;
    for (long j = 0; j <= count; ++j) {
        if (IsOne(coeff(n,j))) {
            SetCoeff(modulus, width*j);
            if (j < count) plain.push_back(j);
        }
        if (IsOne(coeff(d,j))) {
            SetCoeff(modulus, width*j + 1);
            shifted.push_back(j);
        }
    }
    if (deg(d) + 1 >= count || deg(modulus) != 2359296)
        throw std::runtime_error("unexpected block degrees");

    // Store each residue in base t^65536. After squaring, eliminate the high
    // blocks using (t^65536)^count = (n - t^count)(t^65536) + t*d(t^65536).
    std::vector<GF2X> block(2*count);
    block[0] = t;
    for (long step = 0; step < 3072; ++step) {
        for (long i = count; i-- > 0;) {
            GF2X value = sqr(block[i]);
            RightShift(block[2*i+1], value, width);
            trunc(block[2*i], value, width);
        }
        for (long i = 2*count; i-- > count;) {
            for (long j : plain) block[i-count+j] += block[i];
            GF2X times_t = LeftShift(block[i],1);
            bool carry = IsOne(coeff(times_t,width));
            trunc(times_t,times_t,width);
            for (long j : shifted) {
                block[i-count+j] += times_t;
                if (carry) block[i-count+j+1] += 1;
            }
        }
    }
    GF2X residue;
    for (long i = count; i-- > 0;) residue = LeftShift(residue,width) + block[i];
    GF2X common = GCD(modulus,residue+t);
    if (common != GF2X(3,1)+1) throw std::runtime_error("unexpected fixed points");
    std::cout << "Over GF(2^3072) the finite fixed points of the second iterate have polynomial T^3+1.\n";
}
