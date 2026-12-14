// Verify the degree-64 splits and the two original degree-256 numerator products.
// Compile with c++ -std=c++17 -O3 -fopenmp scripts/check_1229_q256_numerator.cpp -lntl -lgmp.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using namespace NTL;
using Matrix = std::array<GF2E, 4>;

GF2X binary(const ZZ& mask) {
    if (mask < 0) throw std::invalid_argument("negative polynomial");
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

GF2E frobenius(GF2E value, int k) {
    while (k--) sqr(value, value);
    return value;
}

// The projectivity which sends (u,v,w) to (0,infinity,1).
Matrix triple(const GF2E& u, const GF2E& v, const GF2E& w) {
    if (u == v || u == w || v == w) throw std::invalid_argument("repeated projective point");
    return {w+v, u*(w+v), w+u, v*(w+u)};
}

Matrix projectivity(const GF2E& alpha, const GF2E& image) {
    const GF2E gamma = frobenius(alpha, 56), reciprocal = inv(alpha);
    const GF2E beta = power(alpha,4)+power(alpha,3)+1+reciprocal+sqr(reciprocal);
    const auto [a,b,c,d] = triple(gamma, frobenius(gamma,32), beta);
    const auto [e,f,g,h] = triple(image, frobenius(image,32), frobenius(image,8));
    Matrix matrix{h*a+f*c, h*b+f*d, g*a+e*c, g*b+e*d};
    if (IsZero(matrix[0]*matrix[3]+matrix[1]*matrix[2]))
        throw std::invalid_argument("singular projectivity");
    for (const auto& entry : matrix)
        if (!IsZero(entry)) {
            const GF2E scale = inv(entry);
            for (auto& x : matrix) {
                x *= scale;
                if (x != frobenius(x,32)) throw std::invalid_argument("matrix outside the half field");
            }
            break;
        }
    return matrix;
}

#include "q256_numerator_product.hpp"

// Return zero for a full split and the binary minimal polynomial of the single
// remaining quadratic otherwise. Its root lives in the ambient field of degree 64.
GF2X neighbour(const GF2X& parent, const GF2X& point, std::vector<NumeratorTerm>* terms, long weight) {
    if (deg(parent) != 64 || deg(point) >= 64 || !IterIrredTest(parent))
        throw std::invalid_argument("invalid degree-64 input");
    GF2E::init(parent);
    GF2E alpha = to_GF2E(GF2X(1,1));
    const auto matrix = projectivity(alpha, to_GF2E(point));
    const auto& [a,b,c,d] = matrix;
    GF2EX t;
    SetX(t);
    const GF2EX h1 = sqr(t), h0 = power(t,6)+power(t,5)+h1+t+1;
    const GF2EX compact = (a*h0+b*h1)*(frobenius(c,8)*t+frobenius(d,8))
                        + (c*h0+d*h1)*(frobenius(a,8)*t+frobenius(b,8));
    const GF2EX target = (t+alpha)*(t+frobenius(alpha,32));
    GF2EX residual, rem;
    DivRem(residual, rem, compact, target);
    if (!IsZero(rem) || IsZero(residual)) throw std::invalid_argument("target does not divide");
    MakeMonic(residual);
    if (terms) {
        const GF2XModulus ambient(parent);
        source_terms(*terms,matrix,alpha,ambient,weight);
        if (deg(residual)>0) {
            const auto roots=FindRoots(residual);
            if (roots.length()!=deg(residual)) throw std::invalid_argument("repeated residual point");
            for (const auto& root:roots)
                if (frobenius(root,32)==root) add_point(*terms,root,ambient,-256*weight);
        }
    }
    if (deg(residual) <= 1) return {};
    const GF2EXModulus modulus(residual);
    GF2EX fixed = t;
    for (int i = 0; i < 32; ++i) SqrMod(fixed, fixed, modulus);
    if (fixed == t) return {};
    const GF2EX linear = GCD(residual, fixed+t), quadratic = residual/linear;
    if (deg(quadratic) != 2 || !IsOne(GCD(quadratic,linear)))
        throw std::invalid_argument("residual has more than one quadratic or a repeated root");
    const GF2EXModulus quad_mod(quadratic);
    GF2EX test = t;
    for (int i = 0; i < 64; ++i) SqrMod(test, test, quad_mod);
    if (test != t) throw std::invalid_argument("quadratic does not split in the full field");
    const auto roots = FindRoots(quadratic);
    if (roots.length() != 2 || frobenius(roots[0],32) != roots[1])
        throw std::invalid_argument("quadratic roots are not a conjugate pair");
    const GF2X child = MinPolyMod(rep(roots[0]), GF2XModulus(parent));
    if (deg(child) != 64) throw std::invalid_argument("unexpected quadratic norm");
    return child;
}

struct Row {
    GF2X parent, image, next, child;
    long weight;
};

int main(int argc,char** argv) {
    const bool expand=(argc==3 || argc==4) && std::string(argv[1])=="--expand";
    if (argc!=1 && !expand) return 2;
    std::ofstream report;
    if (expand) {
        report.open(argv[2]);
        if (!report) throw std::runtime_error("cannot open numerator report");
    }
    ZZ modulus_mask, numerator_mask;
    long count;
    if (!(std::cin >> modulus_mask >> numerator_mask >> count) || count != 68644)
        throw std::invalid_argument("invalid branch header");
    const GF2X f = binary(modulus_mask), numerator = binary(numerator_mask);
    if (deg(f) != 1229 || deg(numerator) != 256 || !IterIrredTest(f) || !IterIrredTest(numerator))
        throw std::invalid_argument("incorrect model or numerator factor");
    const GF2XModulus field(f);
    const GF2X x(1,1), y = PowerXMod(to_ZZ(256), field);
    if (!IsZero(PowerMod(y,6,field)+PowerMod(y,5,field)+SqrMod(y,field)+y+1+MulMod(x,SqrMod(y,field),field)))
        throw std::invalid_argument("incorrect model equation");
    std::vector<Row> rows(count);
    std::map<long,GF2X> products;
    for (auto& row : rows) {
        ZZ mask, image, next;
        if (!(std::cin >> mask >> row.weight >> image >> next))
            throw std::invalid_argument("truncated list of witnesses");
        row.parent = binary(mask);
        row.image = binary(image);
        row.next = binary(next);
        auto it = products.try_emplace(row.weight, GF2X(0,1)).first;
        MulMod(it->second, it->second, row.parent, field);
    }
    std::set<uint64_t> trapped;
    if (expand) {
        for (long i=0; i<2080; ++i) {
            uint64_t mask=0;
            if (!(std::cin>>mask) || (mask>>32)!=1 || !trapped.insert(mask).second)
                throw std::invalid_argument("invalid half-field input set");
        }
    }
    ZZ extra;
    if (std::cin >> extra) throw std::invalid_argument("unexpected trailing witness");
    // The two prior projectivities have 257 source and five residual points.
    const long offset = 256L*256*256 + 256L*128*(257-256*5);
    GF2X lhs = PowerMod(numerator,65536,field), rhs(0,1);
    MulMod(lhs,lhs,PowerXMod(to_ZZ(-offset),field),field);
    for (const auto& [weight, value] : products) {
        if (weight > 0) MulMod(rhs,rhs,PowerMod(value,weight,field),field);
        else MulMod(lhs,lhs,PowerMod(value,-weight,field),field);
    }
    if (lhs != rhs) throw std::invalid_argument("numerator product fails in the degree-1229 field");

    std::vector<std::vector<NumeratorTerm>> output(expand ? count : 0);
    long invalid = 0, repairs = 0;
    #pragma omp parallel for schedule(dynamic,32) reduction(+:invalid,repairs)
    for (long i = 0; i < count; ++i) {
        try {
            Row& row = rows[i];
            auto* terms=expand ? &output[i] : nullptr;
            row.child = neighbour(row.parent,row.image,terms,row.weight);
            if (IsZero(row.next) != IsZero(row.child)) throw std::invalid_argument("missing or extra repair");
            if (!IsZero(row.child)) {
                if (!IsZero(neighbour(row.child,row.next,terms,-row.weight))) throw std::invalid_argument("repair still has a quadratic");
                ++repairs;
            }
        } catch (const std::exception&) {
            ++invalid;
        }
    }
    if (invalid) {
        std::cerr << invalid << " rejected projective witnesses\n";
        return 1;
    }
    std::set<ZZ> children;
    for (const auto& row : rows) if (!IsZero(row.child)) {
        std::vector<unsigned char> bytes(NumBytes(row.child));
        BytesFromGF2X(bytes.data(),row.child,bytes.size());
        children.insert(ZZFromBytes(bytes.data(),bytes.size()));
    }
    if (long(children.size()) != repairs) throw std::invalid_argument("repeated auxiliary quadratic");
    if (expand) {
        long coordinate=256*offset;
        size_t total=0;
        for (long i=0; i<count; ++i) {
            if (IsZero(rows[i].child)) coordinate+=2L*256*32*rows[i].weight;
            total+=output[i].size();
        }
        std::vector<NumeratorTerm> terms;
        terms.reserve(total);
        for (auto& part:output) {
            terms.insert(terms.end(),part.begin(),part.end());
            std::vector<NumeratorTerm>().swap(part);
        }
        check_numerator_product(terms,coordinate,field,numerator,trapped,report,argc==4 ? argv[3] : nullptr);
    }
    std::cout << count-repairs << " " << repairs << "\n";
    for (const auto& child : children) std::cout << child << '\n';
}
