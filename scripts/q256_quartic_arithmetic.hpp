#pragma once
// Scalar quartic splitting through degree 21 and 32-lane arithmetic modulo monic degree-14 polynomials.
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include "q256_bulk_rows.hpp"
using V = __m256i;
using Byte = unsigned char;
using Poly = std::array<Byte,22>;

Byte mul[256][256], inv[256];
int degree(const Poly &p) {
    for(int i=21;i>=0;--i) if(p[i]) return i;
    return -1;
}
Poly gcd(Poly a, Poly b) {
    int n;
    while((n=degree(b))>=0) {
        auto k=inv[b[n]];
        for(int i=0;i<=n;i++) b[i]=mul[k][b[i]];
        for(int j=degree(a);j>=n;j--) {
            auto row=mul[a[j]];
            for(int i=0;i<=n;i++) a[j-n+i]^=row[b[i]];
        }
        std::swap(a,b);
    }
    return a;
}
// Norm of a monic irreducible quartic down to the binary field.
uint32_t norm(Poly p) {
    Byte h[33]={1};
    for(int i=0;i<8;i++) {
        for(int j=4*i;j>=0;j--) {
            auto row=mul[h[j]];
            h[j]=row[p[0]];
            for(int k=1;k<=4;k++) h[j+k]^=row[p[k]];
        }
        for(int k=0;k<=4;k++) p[k]=mul[p[k]][p[k]];
    }
    uint32_t mask=0;
    for(int j=31;j>=0;j--) {
        if(h[j]>1) throw std::runtime_error("norm not binary");
        mask=mask*2+h[j];
    }
    return mask;
}
Poly quotient(Poly a,const Poly& b) {
    Poly q={};
    int n=degree(b);
    for(int j=degree(a)-n;j>=0;j--) {
        q[j]=a[n+j];
        auto row=mul[q[j]];
        for(int k=0;k<=n;k++) a[j+k]^=row[b[k]];
    }
    if(degree(a)!=-1) throw std::runtime_error("division failed");
    return q;
}
void separate(Poly f, uint32_t* labels) {
    int n=degree(f);
    if(n==4) {
        labels[0]=norm(f);
        return;
    }
    // Trace pairing on the product of the quartic fields. Multiples
    // of X^j by the eight basis elements span the binary algebra.
    for(int j=1;j<n;j++) for(int k=1;k<256;k*=2) {
        Poly trace={},v={};
        v[j]=k;
        for(int i=0;i<32;i++) {
            Byte r[41]={};
            for(int l=0;l<n;l++) {
                trace[l]^=v[l];
                r[2*l]=mul[v[l]][v[l]];
            }
            for(int l=2*n-2;l>=n;l--) {
                auto row=mul[r[l]];
                for(int h=0;h<n;h++) r[l-n+h]^=row[f[h]];
            }
            std::copy(r,r+n,v.begin());
        }
        auto a=gcd(f,trace);
        int d=degree(a);
        if(d==0 || d==n) continue;
        separate(a,labels);
        separate(quotient(f,a),labels+d/4);
        return;
    }
    throw std::runtime_error("trace did not separate quartics");
}
inline V times(V x,V y){return _mm256_gf2p8mul_epi8(x,y);}
inline V rep(int v){return _mm256_set1_epi8(v);}
inline void reduce(V* t,const V* m) {
    for(int j=26;j>=14;j--)
        for(int i=0;i<14;i++) t[j-14+i]^=times(t[j],m[i]);
}
