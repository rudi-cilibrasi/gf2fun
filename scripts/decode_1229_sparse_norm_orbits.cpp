// Decode both members of each sparse reciprocal pair in the common generator field.
// The Python driver checks the coordinate, support and norm-bank checksums.
#include "partner_shift_traces_1229.hpp"
#include <NTL/ZZ.h>
#include <fstream>
#include <iostream>

namespace {
using namespace NTL;
using partner_shift_traces::ByteTransform;
constexpr int degree = 1229, pairs = 319583;
using Record = std::array<unsigned char,160>;

GF2X read_polynomial() {
    ZZ value;
    if (!(std::cin >> value) || value < 0 || NumBits(value) > degree+1)
        throw std::runtime_error("invalid field parameter");
    Record bytes;
    BytesFromZZ(bytes.data(),value,bytes.size());
    return GF2XFromBytes(bytes.data(),bytes.size());
}

void decode(const char* input_file, const char* output_file) {
    GF2XModulus field(read_polynomial());
    GF2X period=read_polynomial(), conjugate=period;
    if (deg(field)!=degree) throw std::runtime_error("incorrect common field degree");
    mat_GF2 matrix;
    matrix.SetDims(degree,degree);
    for (int i=0;i<degree;++i) {
        matrix[i]=VectorCopy(conjugate,degree);
        SqrMod(conjugate,conjugate,field);
    }
    if (conjugate!=period) throw std::runtime_error("period orbit failed to close");
    ByteTransform transform;
    transform.build(matrix);
    std::ifstream input(input_file,std::ios::binary);
    std::ofstream output(output_file,std::ios::binary);
    auto next=[&]() {
        Record bytes;
        if (!input.read(reinterpret_cast<char*>(bytes.data()),bytes.size()))
            throw std::runtime_error("short normal coordinate bank");
        GF2X packed=GF2XFromBytes(bytes.data(),bytes.size());
        if (deg(packed)>=degree) throw std::runtime_error("nonzero normal coordinate padding");
        return transform.apply(packed,matrix);
    };
    for (int i=0;i<pairs;++i) {
        int a,b,c;
        if (!(std::cin>>a>>b>>c) || !(0<a && a<b && b<c && c<degree))
            throw std::runtime_error("invalid internal pentanomial exponents");
        GF2X x=next(), inverse=next();
        if (!IsOne(MulMod(x,inverse,field)) ||
            !IsOne(PowerMod(x,degree,field)+PowerMod(x,a,field)+PowerMod(x,b,field)+PowerMod(x,c,field)))
            throw std::runtime_error("reciprocal coordinates or sparse equation failed");
        Record bytes;
        BytesFromGF2X(bytes.data(),x,bytes.size());
        output.write(reinterpret_cast<const char*>(bytes.data()),bytes.size());
    }
    if (input.peek()!=EOF || !output) throw std::runtime_error("incorrect coordinate file length");
    std::cout<<"Verified all 319583 sparse equations and inverse pairs in the common field.\n";
}
}

int main(int argc,char** argv) {
    if (argc!=3) throw std::invalid_argument("expected a normal coordinate bank and output path");
    decode(argv[1],argv[2]);
}
