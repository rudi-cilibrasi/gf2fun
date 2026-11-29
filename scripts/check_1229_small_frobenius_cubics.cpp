// Build with c++ -std=c++17 -O3 -fopenmp check_1229_small_frobenius_cubics.cpp -lntl -lgmp
#include <NTL/GF2EX.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/mat_GF2E.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace NTL;

GF2X from_hex(const std::string& input) {
    GF2X result;
    for (size_t i=0; i<input.size(); ++i) {
        char c=input[input.size()-1-i];
        if (!(c>='0' && c<='9') && !(c>='a' && c<='f'))
            throw std::invalid_argument("bad hexadecimal digit");
        int v=c>='0' && c<='9' ? c-'0' : c-'a'+10;
        for (int j=0; j<4; ++j) if ((v>>j)&1) SetCoeff(result,4*i+j);
    }
    return result;
}

std::string to_hex(const GF2X& input) {
    std::string result;
    for (long i=deg(input)/4; i>=0; --i) {
        int digit=0;
        for (int j=0; j<4; ++j) if (IsOne(coeff(input,4*i+j))) digit|=1<<j;
        result+="0123456789abcdef"[digit];
    }
    return result;
}

GF2E frobenius(GF2E value,int j) {
    while (j--) sqr(value,value);
    return value;
}

std::string pencil_rank(const GF2X& modulus,int j) {
    GF2E::init(modulus);
    const GF2E t=to_GF2E(GF2X(1,1));
    const GF2E u=frobenius((power(t,5)+sqr(t)+1)/(power(t,3)+t),10-j);
    mat_GF2E moore;
    moore.SetDims(6,6);
    int col=0;
    for (int i=0; i<3; ++i) for (int k=i+1; k<4; ++k) {
        GF2E value;
        for (int s=0; s<k-i; ++s) value+=power(u,k-1-s)*power(t,i+s);
        for (int row=0; row<6; ++row) {
            moore[row][col]=value;
            value=frobenius(value,j);
        }
        ++col;
    }
    mat_GF2E relations;
    kernel(relations,transpose(moore));
    const long rank=6-relations.NumRows();
    long common=-1;
    if (rank==5) {
        auto p=relations[0];
        GF2E scale;
        for (const auto& v:p) if (!IsZero(v)) {scale=inv(v);break;}
        for (auto& v:p) {
            v*=scale;
            if (frobenius(v,j)!=v) throw std::runtime_error("Moore kernel failed to descend");
        }
        if (IsZero(p[0]*p[5]+p[1]*p[4]+p[2]*p[3])) {
            std::array<std::array<GF2E,4>,4> alternating;
            int index=0, pivot_i=0, pivot_k=0;
            for (int i=0; i<3; ++i) for (int k=i+1; k<4; ++k) {
                alternating[i][k]=alternating[k][i]=p[index++];
                if (!IsZero(alternating[i][k])) {pivot_i=i;pivot_k=k;}
            }
            GF2EX a,b;
            for (int i=0; i<4; ++i) {
                SetCoeff(a,i,alternating[pivot_i][i]);
                SetCoeff(b,i,alternating[pivot_k][i]);
            }
            common=deg(GCD(a,b));
        }
    }
    return std::to_string(rank)+" "+std::to_string(common);
}

std::string factors(const GF2X& value,bool private_only) {
    vec_pair_GF2X_long parts;
    CanZass(parts,value);
    if (private_only) {
        GF2X pivot;
        for (const auto& part:parts) {
            const GF2X& h=part.a;
            if (deg(h)>deg(pivot) || (deg(h)==deg(pivot) && to_hex(h)>to_hex(pivot))) pivot=h;
        }
        if (deg(pivot)<=80 || !IterIrredTest(pivot)) throw std::runtime_error("invalid private factor");
        GF2X remaining=value, quotient;
        long exponent=0;
        while (divide(quotient,remaining,pivot)) {remaining=quotient;++exponent;}
        if (!exponent) throw std::runtime_error("private factor is absent");
        return to_hex(pivot)+" "+std::to_string(exponent);
    }
    GF2X product(0,1);
    std::ostringstream degrees;
    for (const auto& [h,e]:parts) {
        if (!IterIrredTest(h) || e<1) throw std::runtime_error("invalid compact factor");
        for (long i=0; i<e; ++i) mul(product,product,h);
        degrees<<deg(h)<<" ";
    }
    if (product!=value) throw std::runtime_error("compact factorization failed");
    return degrees.str();
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const std::string mode=argv[1];
    if (mode!="ranks" && mode!="q4" && mode!="private") return 2;
    std::vector<GF2X> inputs;
    for (std::string s; std::cin>>s;) inputs.push_back(from_hex(s));
    std::vector<std::string> output(inputs.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (long i=0; i<static_cast<long>(inputs.size()); ++i) {
        if (mode=="ranks") {
            if (!IterIrredTest(inputs[i])) throw std::runtime_error("reducible partner mask");
            output[i]=pencil_rank(inputs[i],2)+" "+pencil_rank(inputs[i],4);
        } else output[i]=factors(inputs[i],mode=="private");
    }
    for (const auto& row:output) std::cout<<row<<'\n';
}
