// Check three-divisibility for the selected point on y^2+y=x^3.
// Input gives canonical tap triples and their reciprocals, one per line.
// Output contains one byte per input, in the order described by the Python wrapper.
#include <NTL/GF2X.h>
#include "sparse_modulus_1229.hpp"
#include <string>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;
constexpr int degree = 1229;
using Taps = std::array<int,3>;

bool cubic_splits(const GF2XModulus& field, bool translated) {
    // For Z^3=(r+1)Z+1, successive powers Z^(2^i) are uZ+vZ^2.
    GF2X u, v;
    set(u);
    for (int i=0; i<degree; ++i) {
        const GF2X u2 = SqrMod(u, field);
        const GF2X v2 = SqrMod(v, field);
        v = MulByXMod(v2, field) + u2;
        if (!translated) v += v2;
        u = v2;
    }
    return IsOne(u) && IsZero(v);
}

bool witness(const Taps& t) {
    static const Taps named[] = {{2,6,15},{27,50,77},{77,646,861},{166,249,332},
                                 {332,726,1089},{136,683,819}};
    for (const Taps& x:named) if (t==x) return true;
    return false;
}

int geometric_trace(const GF2XModulus& field, GF2X x, GF2X y) {
    GF2X sx, sy;
    bool infinity = true;
    for (int i=0; i<degree; ++i) {
        if (infinity) {
            sx=x; sy=y; infinity=false;
        } else if (sx==x) {
            if (sy!=y) infinity=true;
            else {
                sx=SqrMod(SqrMod(x,field),field);
                sy=SqrMod(SqrMod(y,field),field)+1;
            }
        } else {
            const GF2X slope=MulMod(sy+y,InvMod(sx+x,field),field);
            const GF2X next_x=SqrMod(slope,field)+sx+x;
            sy+=MulMod(slope,sx+next_x,field)+1;
            sx=next_x;
        }
        SqrMod(x,x,field);
        SqrMod(y,y,field);
    }
    if (infinity) return 0;
    if (!IsZero(sx) || deg(sy)>0) throw std::runtime_error("elliptic trace outside E(F2)");
    return IsZero(sy) ? 1 : 2;
}

std::uint8_t classify(const Taps& taps, bool audit, bool trace_audit, bool ntl_squares) {
    GF2X modulus;
    SetCoeff(modulus,0);
    SetCoeff(modulus,degree);
    for (int t:taps) SetCoeff(modulus,t);
    const GF2XModulus field(modulus);
    const GF2 c1=coeff(modulus,degree-1), c2=coeff(modulus,degree-2), c3=coeff(modulus,degree-3);
    const bool translated = IsOne(c1+c1*c2+c3);
    GF2X cube;
    SetCoeff(cube,3);
    if (audit && IsOne(TraceMod(cube,field))!=translated)
        throw std::runtime_error("Newton trace disagrees with field trace");
    if (translated) {
        SetCoeff(cube,2);
        SetCoeff(cube,1);
        SetCoeff(cube,0);
    }

    GF2X y;
    if (ntl_squares) {
        y = cube;
        for (int i=0; i<(degree-1)/2; ++i) {
            SqrMod(y,y,field);
            SqrMod(y,y,field);
            y += cube;
        }
    } else {
        pentanomial_1229::SparseModulus sparse(taps[0],taps[1],taps[2]);
        pentanomial_1229::Element bits{};
        const auto cube_mask = translated ? 15 : 8;
        bits[0] = cube_mask;
        for (int i=0; i<(degree-1)/2; ++i) {
            sparse.square(bits);
            sparse.square(bits);
            bits[0] ^= cube_mask;
        }
        std::array<unsigned char,8*pentanomial_1229::words> bytes{};
        for (std::size_t i=0; i<bytes.size(); ++i)
            bytes[i] = (bits[i/8] >> (8*(i%8))) & 255;
        y = GF2XFromBytes(bytes.data(),bytes.size());
    }
    if (SqrMod(y,field)+y!=cube) throw std::runtime_error("incorrect elliptic lift");

    GF2X previous=modulus, current=y, last_den, den;
    set(den);
    constexpr int bound = (degree-1)/2;
    while (deg(den)<bound && deg(current)>bound) {
        GF2X quotient, remainder;
        DivRem(quotient,remainder,previous,current);
        GF2X next_den = quotient*den+last_den;
        swap(previous,current);
        swap(current,remainder);
        swap(last_den,den);
        swap(den,next_den);
    }
    const bool divisible = deg(den)<bound && deg(current)<=bound;
    if (divisible && (sqr(current)+current*den+cube*sqr(den)!=modulus))
        throw std::runtime_error("incorrect univariate norm");
    if (audit && cubic_splits(field,translated)!=divisible)
        throw std::runtime_error("norm result disagrees with cubic-fibre splitting");
    GF2X x;
    SetCoeff(x,1);
    if (translated) SetCoeff(x,0);
    int trace = 0;
    if (!divisible) {
        if (deg(previous)!=bound+1 || deg(last_den)>=bound ||
            sqr(previous)+previous*last_den+cube*sqr(last_den)!=x*modulus)
            throw std::runtime_error("incorrect norm on a nonprincipal row");
        // At X=0 (or X=1 in the translated model) the remaining point
        // has curve x-coordinate zero and curve y-coordinate previous(X).
        const bool residue = translated ? (weight(previous)%2!=0) : IsOne(ConstTerm(previous));
        const bool den_residue = translated ? (weight(last_den)%2!=0) : IsOne(ConstTerm(last_den));
        if (!den_residue) throw std::runtime_error("invalid residual linear point");
        trace = residue ? 1 : 2;
    }
    if (trace_audit && geometric_trace(field,x,y)!=trace)
        throw std::runtime_error("signed norm component disagrees with the elliptic group law");
    return trace + 4*int(translated);
}

int main(int argc, char** argv) {
    const bool ntl_squares = argc==2 && std::string(argv[1])=="--ntl-squares";
    if (argc!=1 && !ntl_squares) return 1;
    std::vector<Taps> supports;
    Taps t;
    while (std::cin>>t[0]>>t[1]>>t[2]) {
        if (!(0<t[0] && t[0]<t[1] && t[1]<t[2] && t[2]<degree)) return 1;
        supports.push_back(t);
    }
    if (!std::cin.eof() || supports.empty()) return 1;
    std::vector<std::uint8_t> result(supports.size());
    #pragma omp parallel for schedule(dynamic,64)
    for (std::size_t i=0; i<supports.size(); ++i)
        result[i]=classify(supports[i], i%509==0 || witness(supports[i]), i%8191==0 || witness(supports[i]), ntl_squares);
    std::cout.write(reinterpret_cast<const char*>(result.data()),result.size());
    return !std::cout;
}
