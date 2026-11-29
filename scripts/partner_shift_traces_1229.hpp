#pragma once

#include <NTL/GF2X.h>
#include <NTL/mat_GF2.h>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

// Correlate Tr(u^(2^t) v) for all 1229 shifts t in one cyclic product.
namespace partner_shift_traces {
constexpr int n = 1229;
constexpr int samples = 32;
using Sequence = std::array<NTL::GF2X, samples>;
using Keys = std::array<std::uint32_t, n>;

// Many changing bases reuse the same linear map. Tabulate each input byte's
// contribution once, then apply the map by XORing the selected packed rows.
class ByteTransform {
    static constexpr int bytes = (n+7)/8;
    using Block = std::array<unsigned char, ((bytes+7)/8)*8>;
    std::vector<std::array<Block,256>> table;
public:
    void build(const NTL::mat_GF2& matrix) {
        table.resize(bytes);
        for (int j = 0; j < n; ++j) {
            auto& entries = table[j/8];
            const int bit = 1<<(j%8);
            Block row{};
            NTL::BytesFromGF2X(row.data(), NTL::to_GF2X(matrix[j]), bytes);
            for (int i = 0; i < bit; ++i)
                for (std::size_t k = 0; k < row.size(); ++k)
                    entries[i+bit][k] = entries[i][k]^row[k];
        }
    }

    NTL::GF2X apply(const NTL::GF2X& value, const NTL::mat_GF2& matrix) const {
        if (table.empty()) return NTL::to_GF2X(NTL::VectorCopy(value,n)*matrix);
        std::array<unsigned char,bytes> input;
        NTL::BytesFromGF2X(input.data(),value,bytes);
        Block output{};
        for (int j = 0; j < bytes; ++j) {
            const auto& add = table[j][input[j]];
            for (std::size_t k = 0; k < output.size(); ++k) output[k] ^= add[k];
        }
        return NTL::GF2XFromBytes(output.data(),bytes);
    }
};

class NormalBasis {
    NTL::mat_GF2 primal, dual, orbit;
    ByteTransform primal_table, dual_table, from_normal;
    NTL::GF2XModulus cyclic;
public:
    explicit NormalBasis(const NTL::GF2XModulus& field, bool tabulate = false) {
        NTL::GF2X cyclotomic, w;
        NTL::SetCoeff(cyclotomic, n);
        NTL::SetCoeff(cyclotomic, 0);
        NTL::build(cyclic, cyclotomic);
        NTL::SetX(w);
        if (NTL::IsZero(NTL::TraceMod(w, field))) w += 1;
        NTL::mat_GF2 gram;
        orbit.SetDims(n, n);
        gram.SetDims(n, n);
        NTL::vec_GF2 first;
        first.SetLength(n);
        auto conjugate = w;
        for (int i = 0; i < n; ++i) {
            orbit[i] = NTL::VectorCopy(conjugate, n);
            first[i] = NTL::TraceMod(NTL::MulMod(w, conjugate, field), field);
            NTL::SqrMod(conjugate, conjugate, field);
        }
        NTL::GF2 determinant;
        NTL::inv(determinant, primal, orbit);
        if (NTL::IsZero(determinant) || conjugate != w)
            throw std::runtime_error("the chosen element does not give a full normal basis");
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) gram[i][j] = first[(j-i+n)%n];
        dual = primal*gram;
        if (tabulate) {
            primal_table.build(primal);
            dual_table.build(dual);
            from_normal.build(orbit);
        }
    }

    NTL::GF2X conjugate(const NTL::GF2X& reversed_coordinates, int shift) const {
        auto coordinates = NTL::reverse(reversed_coordinates,n) % cyclic.val();
        coordinates = NTL::LeftShift(coordinates,shift) % cyclic.val();
        return from_normal.apply(coordinates,orbit);
    }

    Sequence powers(const NTL::GF2X& u, const NTL::GF2XModulus& field, bool left) const {
        return powers_from(u, NTL::SqrMod(u,field), field, left);
    }

    Sequence powers_from(const NTL::GF2X& start, const NTL::GF2X& step,
                         const NTL::GF2XModulus& field, bool left) const {
        Sequence rows;
        auto z = start;
        for (auto& row : rows) {
            row = left ? primal_table.apply(z,primal) : dual_table.apply(z,dual);
            if (left) row = NTL::reverse(row,n) % cyclic.val();
            z = NTL::MulMod(z, step, field);
        }
        return rows;
    }

    Keys correlate(const Sequence& left, const Sequence& right) const {
        constexpr int bytes = (n+7)/8;
        std::array<std::array<unsigned char, bytes>, samples> lines;
        for (int s = 0; s < samples; ++s) {
            auto product = NTL::MulMod(left[s], right[s], cyclic);
            NTL::BytesFromGF2X(lines[s].data(), product, bytes);
        }
        Keys result{};
        // Transpose four 8 by 8 bit blocks into eight 32-bit trace prefixes.
        for (int k = 0; k < bytes; ++k) {
            std::array<std::uint64_t,4> blocks{};
            for (int g = 0; g < 4; ++g) {
                std::uint64_t z = 0;
                for (int s = 0; s < 8; ++s) z |= std::uint64_t(lines[8*g+s][k]) << (8*s);
                for (auto [shift, mask] : {std::pair<int,std::uint64_t>{7,0x00AA00AA00AA00AAULL},
                                           {14,0x0000CCCC0000CCCCULL}, {28,0x00000000F0F0F0F0ULL}}) {
                    auto delta = (z^(z>>shift)) & mask;
                    z ^= delta^(delta<<shift);
                }
                blocks[g] = z;
            }
            for (int bit = 0; bit < 8 && 8*k+bit < n; ++bit)
                for (int g = 0; g < 4; ++g)
                    result[8*k+bit] |= std::uint32_t((blocks[g]>>(8*bit))&255) << (8*g);
        }
        return result;
    }
};
} // namespace partner_shift_traces
