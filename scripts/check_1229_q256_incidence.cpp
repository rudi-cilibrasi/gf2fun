// g++ -std=c++17 -O3 -mpclmul -fopenmp scripts/check_1229_q256_incidence.cpp -o incidence
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using U=uint32_t;
using L=uint64_t;

inline L cl(U a,U b) {
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0));
}
struct Field {
    U low, reciprocal=0;
    explicit Field(U h):low(h) {
        L rem=L(h)<<32;
        for(int i=31;i>=0;i--) if(rem>>(i+32)&1) {
            reciprocal|=1U<<i;
            rem^=((1ULL<<32)|h)<<i;
        }
    }
    U mul(U a,U b) const {
        L z=cl(a,b);
        U h=z>>32;
        return U(z)^U(cl(h^(cl(h,reciprocal)>>32),low));
    }
    U square(U a) const {return mul(a,a);}
    U power2(U a,int n) const {while(n--) a=square(a);return a;}
    U inverse(U a) const {
        U v=a;
        for(int i=1;i<=4;i++) v=mul(power2(v,1<<(i-1)),v);
        for(int i=3;i>=0;i--) {
            // Append successively 8, 4, 2 and 1 ones.
            U term=a;
            for(int j=0;j<i;j++) term=mul(power2(term,1<<j),term);
            v=mul(power2(v,1<<i),term);
        }
        return square(v);
    }
    U quadric(const U* x) const {
        return mul(x[0],x[5])^mul(x[1],x[4])^mul(x[2],x[3]);
    }
    bool hermitian() const {
        // z*h, h, z*l, l. The coefficients of h and z*l are conjugates.
        U m[4][4]={{0xce,0x67,8,4}};
        for(int i=1;i<4;i++) {
            for(int j=0;j<4;j++) m[i][j]=power2(m[i-1][j],8);
            std::swap(m[i][1],m[i][2]);
        }
        // A nonsingular projectivity cannot send a quartic into the half field.
        if(mul(m[2][1],4)==mul(m[2][3],0x67)) return false;
        for(int j=0;j<4;j++) {
            int i=j;
            while(i<4 && !m[i][j]) ++i;
            if(i==4) return true;
            std::swap(m[i],m[j]);
            for(int k=j+1;k<4;k++) for(int h=j+1;h<4;h++)
                m[k][h]=mul(m[k][h],m[j][j])^mul(m[k][j],m[j][h]);
        }
        return false;
    }
    int classify() const {
        U m[4][6]={{0x10,0x1bc,0x176d,0x338,0x2e5a,0x5054}};
        for(int i=1;i<4;i++)
            for(int j=0;j<6;j++) m[i][j]=power2(m[i-1][j],8);
        int r=0,pivot[4]={},free[2]={},nf=0;
        U scale=1;
        for(int j=0;j<6;j++) {
            int i=r;
            while(i<4 && !m[i][j]) ++i;
            if(i==4) {
                if(nf==2) return 3;
                free[nf++]=j;
                continue;
            }
            std::swap(m[i],m[r]);
            U p=m[r][j];
            for(int h=0;h<4;h++) if(h!=r) {
                U t=m[h][j];
                for(int k=0;k<6;k++)
                    m[h][k]=mul(m[h][k],p)^mul(m[r][k],t);
            }
            for(auto& x:m[r]) x=mul(x,scale);
            scale=mul(scale,p);
            pivot[r++]=j;
        }
        if(r!=4 || !scale) return -1;
        U x[6]={}, y[6]={}, z[6];
        x[free[0]]=y[free[1]]=scale;
        for(int i=0;i<4;i++) {
            x[pivot[i]]=m[i][free[0]];
            y[pivot[i]]=m[i][free[1]];
        }
        for(int i=0;i<6;i++) z[i]=x[i]^y[i];
        U a=quadric(x),c=quadric(y),b=quadric(z)^a^c;
        if(!b) return (a||c)?1:3;
        if(!a || !c) return 2;
        U t=mul(mul(a,c),inverse(square(b)));
        U sum=t;
        for(int i=1;i<8;i++) sum=square(sum)^t;
        return sum==1 ? 0 : sum==0 ? 2 : -1;
    }
};

int main(int argc,char** argv) {
    bool both=argc==4 && std::string(argv[3])=="--hermitian";
    if(argc!=3 && !both) return 2;
    std::vector<L> entries;
    for(int i=1;i<=2;i++) {
        std::ifstream input(argv[i]);
        L mask,last=0;
        int64_t weight;
        while(input>>mask>>weight) {
            if(mask<=last || mask>>32!=1 || !weight) return 3;
            entries.push_back((mask<<2)|i);
            last=mask;
        }
        if(!input.eof()) return 4;
    }
    std::sort(entries.begin(),entries.end());
    size_t n=0;
    for(auto e:entries) {
        if(n && (entries[n-1]>>2)==(e>>2)) entries[n-1]|=e;
        else entries[n++]=e;
    }
    entries.resize(n);
    long counts[18]={};
    int failed=0;
    #pragma omp parallel for schedule(static) reduction(+:counts[:18],failed)
    for(size_t i=0;i<n;i++) {
        Field field(U(entries[i]>>2));
        int result=field.classify();
        if(result<0) {++failed;continue;}
        if(entries[i]&1) counts[result]++;
        if(entries[i]&2) counts[4+result]++;
        counts[8+result]++;
        if(both && field.hermitian()) {
            int k=result==0?12:15;
            if(entries[i]&1) counts[k]++;
            if(entries[i]&2) counts[k+1]++;
            counts[k+2]++;
        }
    }
    if(failed) {std::cerr<<failed<<" failures\n";return 5;}
    for(int j=0;j<12;j++) std::cout<<counts[j]<<(j%4==3?'\n':' ');
    if(both) for(int j=12;j<18;j++) std::cout<<counts[j]<<(j%3==2?'\n':' ');
}
