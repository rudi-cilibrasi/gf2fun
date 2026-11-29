// NTL backend for degree-1229 order checks. Input and output use decimal integers.
// --residues accepts composite polynomial representatives, e.g. F(B(T)).
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using NTL::GF2X;
using NTL::GF2XModulus;
using NTL::ZZ;

static GF2X binary_polynomial(const ZZ& mask) {
    GF2X f;
    for (long i = 0; i < NTL::NumBits(mask); ++i)
        if (NTL::bit(mask, i)) NTL::SetCoeff(f, i);
    return f;
}

// The same base is raised to a different exponent on each row.
constexpr long window = 6;
using Powers = std::vector<std::array<GF2X, 1L << window>>;

static Powers fixed_powers(GF2X base, long bits, const GF2XModulus& field) {
    Powers powers((bits + window - 1) / window);
    for (auto& column : powers) {
        NTL::set(column[0]);
        for (size_t j = 1; j < column.size(); ++j)
            NTL::MulMod(column[j], column[j-1], base, field);
        NTL::MulMod(base, column.back(), base, field);
    }
    return powers;
}

static GF2X remove_cofactor_part(GF2X value, const ZZ& log, const Powers& powers,
                                 const GF2XModulus& field) {
    long offset = 0;
    for (const auto& column : powers) {
        long digit = 0;
        for (long i = 0; i < window; ++i) digit += NTL::bit(log, offset+i) << i;
        if (digit != 0) NTL::MulMod(value, value, column[digit], field);
        offset += window;
    }
    return value;
}

struct Row {
    ZZ mask, log;
    long terms = 0, missing = 0;
};

int main(int argc, char** argv) {
    const bool projected_only = argc == 2 && std::string(argv[1]) == "--projected";
    const bool extended = argc == 2 && std::string(argv[1]) == "--extended";
    const bool residues = argc == 2 && std::string(argv[1]) == "--residues";
    const bool full = argc == 2 && std::string(argv[1]) == "--full";
    const bool component = argc == 3 && std::string(argv[1]) == "--component";
    if (argc != 1 && !projected_only && !extended && !residues && !full && !component) return 1;
    ZZ modulus_mask;
    std::array<ZZ, 4> primes;
    if (!(std::cin >> modulus_mask >> primes[0] >> primes[1] >> primes[2] >> primes[3])) return 1;
    const GF2X modulus = binary_polynomial(modulus_mask);
    if (NTL::deg(modulus) != 1229 || !NTL::IterIrredTest(modulus)) return 1;
    const GF2XModulus field(modulus);
    const ZZ order = NTL::power2_ZZ(1229) - 1;
    const ZZ small = primes[0]*primes[1], large = primes[2]*primes[3];
    const ZZ known = small*large, cofactor = order/known;
    if (known*cofactor != order || NTL::GCD(known, cofactor) != 1) return 1;
    const ZZ exponent_modulus = component ? NTL::to_ZZ(argv[2]) : (full ? order : cofactor);
    if (exponent_modulus <= 1 || order % exponent_modulus != 0) return 1;
    const ZZ index = order / exponent_modulus;
    const ZZ projector = (full || component) ? index : known*NTL::InvMod(known % cofactor, cofactor);
    const Powers powers = fixed_powers(NTL::PowerXMod(order-projector, field),
                                       NTL::NumBits(exponent_modulus), field);
    std::vector<Row> rows;
    ZZ mask, log;
    while (std::cin >> mask) {
        if (!(std::cin >> log)) return 1;
        rows.push_back({mask, log});
    }
    if (!std::cin.eof() || rows.empty()) return 1;
    bool valid = true;
    #pragma omp parallel reduction(&&:valid)
    {
        const GF2XModulus local_field(modulus);
        #pragma omp for schedule(static)
        for (size_t i = 0; i < rows.size(); ++i) {
            Row& row = rows[i];
            const GF2X p = binary_polynomial(row.mask);
            if (row.mask <= 1 || NTL::deg(p) >= 1229 || (!residues && !full && !component && !NTL::IterIrredTest(p)) ||
                row.log < 0 || row.log >= exponent_modulus) {
                valid = false;
                continue;
            }
            const GF2X value = component ? NTL::PowerMod(p, index, local_field) : p;
            const GF2X v = remove_cofactor_part(value, row.log, powers, local_field);
            if (full || component) {
                if (!NTL::IsOne(v)) valid = false;
                continue;
            }
            if (projected_only) {
                if (!NTL::IsOne(NTL::PowerMod(v, known, local_field))) valid = false;
                continue;
            }
            if ((!extended && !residues && 20 % NTL::deg(p)) || NTL::GCD(row.log, cofactor) != 1) {
                valid = false;
                continue;
            }
            const GF2X small_part = NTL::PowerMod(v, large, local_field);
            const GF2X large_part = NTL::PowerMod(v, small, local_field);
            const GF2X first = NTL::PowerMod(small_part, primes[1], local_field);
            // v^known = 1 is exactly the published projected logarithm identity.
            if (!NTL::IsOne(NTL::PowerMod(first, primes[0], local_field))) {
                valid = false;
                continue;
            }
            row.missing = NTL::IsOne(first) + 2*NTL::IsOne(NTL::PowerMod(small_part, primes[0], local_field))
                        + 4*NTL::IsOne(NTL::PowerMod(large_part, primes[3], local_field))
                        + 8*NTL::IsOne(NTL::PowerMod(large_part, primes[2], local_field));
            // Each nonconstant p(x) has degree 1229 because the extension has prime degree.
            const GF2X minimal = NTL::IrredPolyMod(p, local_field);
            if (NTL::deg(minimal) != 1229) valid = false;
            row.terms = NTL::weight(minimal);
        }
    }
    if (!valid) {
        std::cerr << "A field identity, irreducibility, or degree check failed.\n";
        return 1;
    }
    if (full || component) {
        std::cout << "Verified all " << rows.size() << (full ? " full field" : " component") << " identities.\n";
        return 0;
    }
    if (projected_only) {
        std::cout << "Verified irreducibility and all " << rows.size() << " projected field identities.\n";
        return 0;
    }
    for (const Row& row : rows)
        std::cout << row.mask << ' ' << row.terms << ' ' << row.missing << '\n';
}
