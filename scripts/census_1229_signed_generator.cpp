// Minimum weight among powers of the certified generator with up to three
// cyclically nonadjacent signed binary digits, up to sign and rotation.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <iostream>
#include <utility>
#include <string>

#include "signed_digits_1229.hpp"

using signed_digits_1229::n;
using signed_digits_1229::representatives;
using Minimum = std::pair<long, int>;

int main(int argc, char** argv) {
    const bool inverse = argc == 2 && std::string(argv[1]) == "--inverse";
    if (argc != 1 && !inverse) return 1;
    const NTL::ZZ group = NTL::power2_ZZ(n)-1;
    NTL::ZZ mask;
    if (!(std::cin >> mask) || NTL::NumBits(mask) != n+1) return 1;
    NTL::GF2X f, x(1,1);
    for (int i = 0; i <= n; ++i) if (NTL::bit(mask,i)) NTL::SetCoeff(f,i);
    if (!NTL::IterIrredTest(f)) return 1;
    const NTL::GF2XModulus field(f);
    std::array<NTL::GF2X,n> pos, neg;
    pos[0] = x;
    neg[0] = NTL::InvMod(x,f);
    for (int j = 1; j < n; ++j) {
        NTL::SqrMod(pos[j],pos[j-1],field);
        NTL::SqrMod(neg[j],neg[j-1],field);
    }
    const auto rows = representatives();
    if (rows.size() != 1000827) return 1;
    Minimum best{n+2,0};
    bool valid = true;
    int count = 0;
    #pragma omp parallel reduction(&&:valid) reduction(+:count)
    {
        const NTL::GF2XModulus local_field(f);
        Minimum local = {n+2,0};
        #pragma omp for schedule(dynamic,128)
        for (int i = 0; i < int(rows.size()); ++i) {
            auto [a,b,s,t] = rows[i];
            NTL::GF2X z = x;
            if (inverse) {
                const NTL::ZZ e = 1 + s*NTL::power2_ZZ(a) + t*NTL::power2_ZZ(b);
                NTL::ZZ k;
                if (NTL::InvModStatus(k,e % group,group)) continue;
                z = NTL::PowerXMod(k,local_field);
            } else {
                if (s) NTL::MulMod(z,z,(s>0 ? pos : neg)[a],local_field);
                if (t) NTL::MulMod(z,z,(t>0 ? pos : neg)[b],local_field);
            }
            ++count;
            auto poly = NTL::IrredPolyMod(z,local_field);
            if (NTL::deg(poly) != n) valid = false;
            local = std::min(local,Minimum{NTL::weight(poly),i});
        }
        #pragma omp critical
        best = std::min(best,local);
    }
    auto [a,b,s,t] = rows[best.second];
    if (!valid) return 1;
    std::cout << count << ' ' << best.first << ' ' << a << ' ' << s << ' ' << b << ' ' << t << '\n';
}
