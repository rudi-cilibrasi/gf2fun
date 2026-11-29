// Exhaustively check irreducibility and the five available order projections in degree 1229.
#include "sparse_modulus_1229.hpp"
#include <iostream>
#include <string>

namespace {
using namespace pentanomial_1229;
using Exponents = std::array<NTL::ZZ, 5>;

Exponents order_tests() {
    const NTL::ZZ group = NTL::power2_ZZ(degree)-1;
    const std::array<NTL::ZZ, 4> primes = {
        NTL::to_ZZ(36871), NTL::to_ZZ(46703), NTL::conv<NTL::ZZ>("10543179280661916121033"),
        NTL::conv<NTL::ZZ>("9536289355314392579996071515160583098298616686033085857")
    };
    Exponents tests;
    tests[4] = 1;
    for (int i = 0; i < 4; ++i) {
        tests[i] = group/primes[i];
        tests[4] *= primes[i];
    }
    return tests;
}

void verify_arithmetic(const Exponents &tests) {
    const std::array<std::array<int, 3>, 6> cases = {{
        {2,6,15}, {27,50,77}, {64,128,1152}, {1,1167,1228}, {2,1224,1227}, {609,614,620}
    }};
    for (auto taps : cases) {
        SparseModulus packed(taps[0], taps[1], taps[2]);
        NTL::GF2X f;
        for (int i : {0, taps[0], taps[1], taps[2], degree}) NTL::SetCoeff(f, i);
        if (packed.irreducible() != static_cast<bool>(NTL::IterIrredTest(f)))
            throw std::runtime_error("irreducibility disagrees with NTL");
        const NTL::GF2XModulus modulus(f);
        for (const auto &e : tests) {
            const auto v = packed.power(e);
            const auto check = NTL::PowerXMod(e, modulus);
            for (int i = 0; i < degree; ++i)
                if (((v[i/64] >> (i%64)) & 1) != NTL::IsOne(NTL::coeff(check, i)))
                    throw std::runtime_error("packed power disagrees with NTL");
        }
    }
}

struct Result {
    Counts counts;
    long irreducibles = 0;
    std::array<long, 32> missing{};
    std::vector<std::array<int, 3>> taps;
};

Result check(int a, const std::vector<SmallFactor> &factors, const Exponents &tests, bool list) {
    Result r;
    r.counts = visit_tap(a, factors, [&](int b, int c) {
        const SparseModulus f(a, b, c);
        if (!f.irreducible()) return;
        ++r.irreducibles;
        int missing = 0;
        for (int j = 0; j < 5; ++j)
            if (f.power(tests[j]) == Element{1}) missing |= 1 << j;
        ++r.missing[missing];
        if (missing || list) r.taps.push_back({b, c, missing});
    });
    return r;
}
}

int main(int argc, char **argv) {
    const bool list = argc > 1 && std::string(argv[1]) == "--list";
    const int arg = list ? 2 : 1;
    int first = 1, last = degree/2;
    if (argc == arg+2) {
        first = std::stoi(argv[arg]);
        last = std::stoi(argv[arg+1]);
    }
    if ((argc != arg && argc != arg+2) || first < 1 || last < first || last > degree/2) {
        std::cerr << "usage: census_1229_pentanomials [--list] [first_tap last_tap]\n";
        return 2;
    }
    const auto tests = order_tests();
    verify_arithmetic(tests);
    const auto factors = small_factors();
    std::vector<Result> results(last-first+1);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int a = first; a <= last; ++a) results[a-first] = check(a, factors, tests, list);
    if (list) {
        std::cout << "a,b,c,missing_mask\n";
        for (int a = first; a <= last; ++a)
            for (auto row : results[a-first].taps)
                std::cout << a << ',' << row[0] << ',' << row[1] << ',' << row[2] << '\n';
        return 0;
    }
    std::cout << "smallest_tap,supports,no_small_factor,irreducibles,all_five,missing_p1,missing_p2,missing_both,other\n";
    std::cerr << "a,b,c,missing_mask\n";
    for (int a = first; a <= last; ++a) {
        const auto &r = results[a-first];
        std::cout << a << ',' << r.counts.supports << ',' << r.counts.tested << ',' << r.irreducibles;
        long other = r.irreducibles;
        for (int i = 0; i < 4; ++i) {
            std::cout << ',' << r.missing[i];
            other -= r.missing[i];
        }
        std::cout << ',' << other << '\n';
        for (auto row : r.taps)
            std::cerr << a << ',' << row[0] << ',' << row[1] << ',' << row[2] << '\n';
    }
}
