// Build with c++ -O3 -std=c++17 -fopenmp and link NTL and GMP.
// Input: common binary field modulus, then one common-coordinate field element per line.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <NTL/mat_GF2.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;
using Word = std::uint64_t;
constexpr int degree = 1229, height = 20;
constexpr int columns = (height+1)*(height+1);
constexpr int words = (columns+14+63)/64;
constexpr int rows = 64*words;
using Column = std::array<Word, words>;

GF2X binary_polynomial(const ZZ& packed) {
    std::vector<unsigned char> bytes(NumBytes(packed));
    BytesFromZZ(bytes.data(), packed, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

mat_GF2 inverse_power_basis(const GF2X& source, const GF2XModulus& field) {
    mat_GF2 basis;
    basis.SetDims(degree, degree);
    GF2X power;
    set(power);
    for (int i=0; i<degree; ++i) {
        vec_GF2 row = to_vec_GF2(power);
        row.SetLength(degree);
        basis[i] = row;
        MulMod(power, power, source, field);
    }
    return inv(basis);
}

int full_field_rank(const GF2XModulus& field, const std::vector<GF2X>& powers) {
    std::vector<GF2X> basis(degree);
    int rank = 0;
    for (const GF2X& power : powers) {
        GF2X value = power;
        for (int a=0; a<=height; ++a) {
            GF2X column = value;
            while (!IsZero(column) && !IsZero(basis[deg(column)])) column += basis[deg(column)];
            if (!IsZero(column)) {
                basis[deg(column)] = column;
                ++rank;
            }
            MulByXMod(value, value, field);
        }
    }
    return rank;
}

struct Projection {
    GF2XModulus field;
    GF2X inverse_reciprocal;
    GF2X multiplier;

    explicit Projection(const GF2X& modulus) :
        field(modulus), inverse_reciprocal(InvTrunc(reverse(modulus, degree), rows+height)) {
        // A fixed nonzero multiplier chooses the linear projection. A poor choice
        // can only trigger more full-field rank calculations.
        Word seed = 0xbe2c9d7e07857f31ULL;
        for (int offset=0; offset<degree; offset+=64) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            for (int bit=0; bit<64 && offset+bit<degree; ++bit)
                if ((seed >> bit) & 1) SetCoeff(multiplier, offset+bit);
        }
    }

    bool full_rank(const std::vector<GF2X>& powers) const {
        std::array<Column, rows> pivots{};
        for (const GF2X& power : powers) {
            const GF2X value = MulMod(multiplier, power, field);
            const GF2X series = MulTrunc(reverse(value, degree-1), inverse_reciprocal, rows+height);
            std::array<unsigned char, 8*(words+1)> bytes{};
            BytesFromGF2X(bytes.data(), series, bytes.size());
            std::array<Word, words+1> bits{};
            for (std::size_t k=0; k<bytes.size(); ++k)
                bits[k/8] |= Word(bytes[k]) << (8*(k%8));

            for (int a=0; a<=height; ++a) {
                Column column{};
                for (int j=0; j<words; ++j) {
                    column[j] = bits[j] >> a;
                    if (a) column[j] |= bits[j+1] << (64-a);
                }
                bool independent = false;
                for (int j=0; j<words && !independent; ++j) {
                    while (column[j]) {
                        const int pivot = 64*j + __builtin_ctzll(column[j]);
                        if (!pivots[pivot][j]) {
                            pivots[pivot] = column;
                            independent = true;
                            break;
                        }
                        for (int k=j; k<words; ++k) column[k] ^= pivots[pivot][k];
                    }
                }
                if (!independent) return false;
            }
        }
        return true;
    }
};

long small_mask(const GF2X& polynomial) {
    long packed = 0;
    for (long i=0; i<=deg(polynomial); ++i)
        if (IsOne(coeff(polynomial,i))) packed |= 1L << i;
    return packed;
}

void sparse_images(const GF2XModulus& common, const std::vector<GF2X>& sources) {
    for (int i=0; i<34; ++i) {
        const mat_GF2 back = inverse_power_basis(sources[i], common);
        const GF2XModulus field(MinPolyMod(sources[i], common));
        #pragma omp parallel for schedule(dynamic)
        for (int j=34; j<67; ++j) {
            vec_GF2 common_vector = to_vec_GF2(sources[j]);
            common_vector.SetLength(degree);
            const GF2X y = to_GF2X(common_vector*back);
            if (CompMod(y, sources[i], common)!=sources[j])
                throw std::runtime_error("incorrect sparse-root coordinates");
            GF2X value = y;
            for (int k=0; k<degree; ++k) {
                GF2X previous = field.f, current = value, last_den, denominator;
                set(denominator);
                while (deg(denominator)<=height && deg(current)>height) {
                    GF2X quotient, remainder;
                    DivRem(quotient, remainder, previous, current);
                    GF2X next_den = quotient*denominator + last_den;
                    swap(previous, current);
                    swap(current, remainder);
                    swap(last_den, denominator);
                    swap(denominator, next_den);
                }
                if (deg(denominator)<=height && deg(current)<=height) {
                    if (!IsOne(GCD(current, denominator)) || MulMod(denominator,value,field)!=current)
                        throw std::runtime_error("invalid rational reconstruction");
                    #pragma omp critical
                    std::cout << "image " << i << ' ' << j-34 << ' ' << k << ' '
                              << small_mask(current) << ' ' << small_mask(denominator) << '\n';
                }
                SqrMod(value, value, field);
            }
            if (value!=y) throw std::runtime_error("sparse-root orbit failed to close");
            #pragma omp critical
            std::cout << "sweep " << i << ' ' << j-34 << ' ' << degree << '\n';
        }
    }
}

int main(int argc, char** argv) {
    const bool images = argc==2 && std::string(argv[1])=="--images";
    if (argc!=1 && !images) return 1;
    ZZ packed;
    if (!(std::cin >> packed)) return 1;
    const GF2XModulus common(binary_polynomial(packed));
    std::vector<GF2X> sources;
    while (std::cin >> packed) sources.push_back(binary_polynomial(packed));
    if (!std::cin.eof() || sources.size()!=(images ? 67 : 36) || deg(common)!=degree) return 1;
    if (images) {
        sparse_images(common, sources);
        return 0;
    }
    for (int i=0; i<36; ++i) {
        const mat_GF2 back = inverse_power_basis(sources[i], common);
        const GF2X minimal = MinPolyMod(sources[i], common);
        if (deg(minimal)!=degree) throw std::runtime_error("source has wrong degree");
        const Projection projection(minimal);
        #pragma omp parallel for schedule(dynamic)
        for (int j=i+(i>=34); j<36; ++j) {
            vec_GF2 common_vector = to_vec_GF2(sources[j]);
            common_vector.SetLength(degree);
            const GF2X y = to_GF2X(common_vector*back);
            if (CompMod(y, sources[i], common)!=sources[j])
                throw std::runtime_error("incorrect change of power basis");
            std::vector<GF2X> powers(height+1);
            set(powers[0]);
            for (int b=1; b<=height; ++b) powers[b]=MulMod(powers[b-1], y, projection.field);
            int fallbacks = 0;
            for (int k=0; k<degree; ++k) {
                const bool full = projection.full_rank(powers);
                if (!full || (k%257==0 && j%15==0)) {
                    const int rank = full_field_rank(projection.field, powers);
                    if (full && rank!=columns) throw std::runtime_error("inconsistent rank projection");
                    if (!full) ++fallbacks;
                    if (rank<columns) {
                        #pragma omp critical
                        std::cout << "rank " << i << ' ' << j << ' ' << k << ' ' << rank << '\n';
                    }
                }
                for (int b=1; b<=height; ++b) SqrMod(powers[b], powers[b], projection.field);
            }
            if (powers[1]!=y) throw std::runtime_error("Frobenius orbit failed to close");
            #pragma omp critical
            std::cout << "pair " << i << ' ' << j << ' ' << degree << ' ' << fallbacks << '\n';
        }
    }
}
