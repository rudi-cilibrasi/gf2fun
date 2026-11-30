// Compare the cofactor projections of the six projective images of each
// reciprocal pentanomial pair with the solved height-two norm bank.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
using Coordinate = std::array<unsigned char, 160>;
struct Row {
    Coordinate polynomial;
    uint32_t id;
};

std::vector<Coordinate> read_bank(const char* path, size_t count) {
    std::ifstream input(path, std::ios::binary | std::ios::ate);
    if (!input || input.tellg() != std::streamoff(count * sizeof(Coordinate)))
        throw std::runtime_error("wrong coordinate bank size");
    std::vector<Coordinate> values(count);
    input.seekg(0);
    input.read(reinterpret_cast<char*>(values.data()), count * sizeof(Coordinate));
    if (!input) throw std::runtime_error("short coordinate bank");
    return values;
}

Coordinate orbit_key(const GF2X& z, const GF2XModulus& field) {
    const GF2X polynomial = MinPolyMod(z + InvMod(z, field), field);
    Coordinate bytes{};
    BytesFromGF2X(bytes.data(), polynomial, bytes.size());
    return bytes;
}

GF2XModulus read_field() {
    ZZ modulus;
    if (!(std::cin >> modulus) || NumBits(modulus) != 1230)
        throw std::runtime_error("expected a degree-1229 field modulus");
    GF2X f;
    for (long i = 0; i < NumBits(modulus); ++i)
        if (bit(modulus, i)) SetCoeff(f, i);
    return GF2XModulus(f);
}

std::array<GF2X, 3> projective_images(const GF2X& r, const ZZ& power, const GF2XModulus& field) {
    const GF2X x = PowerMod(r, power, field);
    const GF2X y = PowerMod(r + 1, power, field);
    return {x, y, MulMod(y, InvMod(x, field), field)};
}

Coordinate packed(const GF2X& value) {
    Coordinate bytes{};
    BytesFromGF2X(bytes.data(), value, bytes.size());
    return bytes;
}

void write_projected_polynomials(const char* input, size_t count, const char* output) {
    const auto field = read_field();
    ZZ exponent;
    if (!(std::cin >> exponent) || exponent <= 0 || (power2_ZZ(1229)-1) % exponent != 0)
        throw std::invalid_argument("invalid projection exponent");
    auto records = read_bank(input, count);
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i=0; i<count; ++i) {
        const auto& record = records[i];
        const GF2X z = PowerMod(GF2XFromBytes(record.data(),record.size()),exponent,field);
        records[i] = packed(MinPolyMod(z,field));
    }
    std::ofstream out(output,std::ios::binary);
    out.write(reinterpret_cast<const char*>(records.data()),records.size()*sizeof(Coordinate));
    out.close();
    if (!out) throw std::runtime_error("cannot write projected minimal polynomials");
}

std::map<Coordinate, uint16_t> logarithms(long prime, const ZZ& group, const GF2XModulus& field) {
    if (prime <= 1 || prime > UINT16_MAX) throw std::runtime_error("invalid logarithm table size");
    const GF2X base = PowerXMod(group / prime, field);
    GF2X value = to_GF2X(1);
    std::map<Coordinate, uint16_t> table;
    for (long i = 0; i < prime; ++i) {
        table.emplace(packed(value), i);
        MulMod(value, value, base, field);
    }
    if (long(table.size()) != prime || !IsOne(value)) throw std::runtime_error("short prime cycle");
    return table;
}

void primary_tests(const char* sparse_file, const char* digit_file) {
    constexpr size_t count = 319583;
    const auto field = read_field();
    std::array<ZZ, 4> primes;
    for (auto& p : primes)
        if (!(std::cin >> p) || p <= 1) throw std::runtime_error("invalid prime index");
    ZZ group = power2_ZZ(1229) - 1, known(1);
    for (const auto& p : primes) known *= p;
    if (group % known != 0) throw std::runtime_error("invalid field order");
    const auto roots = read_bank(sparse_file, count);
    std::vector<std::array<int, 3>> flags(count);
    const ZZ cofactor = group / known;
    const std::array<std::map<Coordinate, uint16_t>, 2> tables{
        logarithms(conv<long>(primes[0]), group, field), logarithms(conv<long>(primes[1]), group, field)};
    std::vector<std::array<uint16_t, 4>> digits(count);
    std::array<std::vector<Coordinate>, 2> keys;
    for (auto& bank : keys) bank.resize(3 * count);
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i = 0; i < count; ++i) {
        auto& value = roots[i];
        const GF2X r = GF2XFromBytes(value.data(), value.size());
        const GF2X x = PowerMod(r, cofactor, field);
        const GF2X y = PowerMod(r + 1, cofactor, field);
        for (size_t j = 0; j < primes.size(); ++j) {
            const ZZ exponent = known / primes[j];
            const GF2X a = PowerMod(x, exponent, field), b = PowerMod(y, exponent, field);
            if (j < 2) {
                digits[i][2*j] = tables[j].at(packed(a));
                digits[i][2*j+1] = tables[j].at(packed(b));
            } else {
                auto& bank = keys[j-2];
                const GF2X c = MulMod(b, InvMod(a, field), field);
                bank[3*i] = orbit_key(a, field);
                bank[3*i+1] = orbit_key(b, field);
                bank[3*i+2] = orbit_key(c, field);
            }
            if (IsOne(a)) flags[i][0] |= 1 << j;
            if (IsOne(b)) flags[i][1] |= 1 << j;
            if (a == b) flags[i][2] |= 1 << j;
        }
    }
    for (size_t i = 0; i < count; ++i) {
        const auto& row = flags[i];
        if (row[0] || row[1] || row[2])
            std::cout << "exception " << i << ' ' << row[0] << ' ' << row[1] << ' ' << row[2] << '\n';
    }
    for (size_t j = 0; j < keys.size(); ++j) {
        auto& bank = keys[j];
        std::sort(bank.begin(), bank.end());
        const auto last = std::unique(bank.begin(), bank.end());
        std::cout << "prime " << primes[2+j] << " classes " << last-bank.begin() << '\n';
    }
    std::ofstream out(digit_file, std::ios::binary);
    for (const auto& row : digits)
        for (uint16_t value : row) {
            out.put(char(value & 255));
            out.put(char(value >> 8));
        }
    out.close();
    if (!out) throw std::runtime_error("cannot write small-prime logarithms");
    std::cout << "primary rows " << count << '\n';
}

void compare(const char* linear_file, const char* cubic_file, const char* sparse_file) {
    constexpr size_t linear = 524800, cubic = 349867, sparse = 319583;
    const auto field = read_field();
    ZZ power;
    if (!(std::cin >> power) || power <= 0 || (power2_ZZ(1229)-1) % power != 0)
        throw std::runtime_error("invalid projection exponent");
    auto norms = read_bank(linear_file, linear);
    const auto cubics = read_bank(cubic_file, cubic);
    norms.insert(norms.end(), cubics.begin(), cubics.end());
    const auto roots = read_bank(sparse_file, sparse);
    std::vector<Row> rows(norms.size() + 3 * sparse);
    #pragma omp parallel for schedule(dynamic,64)
    for (size_t i = 0; i < norms.size(); ++i) {
        const auto& value = norms[i];
        const GF2X z = PowerMod(GF2XFromBytes(value.data(), value.size()), power, field);
        rows[i] = {orbit_key(z, field), uint32_t(i)};
    }
    std::cerr << "Projected " << norms.size() << " norms." << std::endl;
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i = 0; i < roots.size(); ++i) {
        const auto& value = roots[i];
        const GF2X r = GF2XFromBytes(value.data(), value.size());
        const auto projected = projective_images(r, power, field);
        for (size_t j = 0; j < projected.size(); ++j) {
            const size_t id = norms.size() + 3 * i + j;
            rows[id] = {orbit_key(projected[j], field), uint32_t(id)};
        }
    }
    // Plant the first norm, its inverse square, and a conjugate in the
    // three projective charts. Each must recover the actual norm orbit.
    const GF2X anchor = GF2XFromBytes(norms[0].data(), norms[0].size());
    const GF2X inverse_square = InvMod(SqrMod(anchor, field), field);
    const GF2X conjugate = SqrMod(SqrMod(anchor, field), field);
    const std::array<GF2X,3> controls{anchor, inverse_square + 1, InvMod(conjugate + 1, field)};
    for (size_t j = 0; j < controls.size(); ++j)
        if (orbit_key(projective_images(controls[j], power, field)[j], field) != rows[0].polynomial)
            throw std::runtime_error("planted projective chart failed");
    std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        if (a.polynomial != b.polynomial) return a.polynomial < b.polynomial;
        return a.id < b.id;
    });
    size_t classes = 0, short_rows = 0, mixed = 0, repeat_groups = 0;
    for (size_t i = 0; i < rows.size();) {
        size_t j = i + 1;
        while (j < rows.size() && rows[j].polynomial == rows[i].polynomial) ++j;
        const auto& v = rows[i].polynomial;
        if (deg(GF2XFromBytes(v.data(), v.size())) != 1229) short_rows += j - i;
        if (j > i + 1) {
            ++repeat_groups;
            std::cout << "repeat";
            for (size_t t = i; t < j; ++t) std::cout << ' ' << rows[t].id;
            std::cout << '\n';
        }
        if (rows[i].id < norms.size() && rows[j-1].id >= norms.size()) ++mixed;
        ++classes;
        i = j;
    }
    std::cout << "rows " << rows.size() << " classes " << classes << " short " << short_rows
              << " repeat_groups " << repeat_groups << " mixed " << mixed << '\n';
}
}
int main(int argc, char** argv) {
    if (argc == 5 && std::string(argv[1]) == "--projected-polynomials") {
        write_projected_polynomials(argv[2],std::stoul(argv[3]),argv[4]);
        return 0;
    }
    if (argc == 4 && std::string(argv[1]) == "--primary") {
        primary_tests(argv[2], argv[3]);
        return 0;
    }
    if (argc != 4) throw std::invalid_argument("expected linear, cubic and sparse coordinate banks");
    compare(argv[1], argv[2], argv[3]);
}
