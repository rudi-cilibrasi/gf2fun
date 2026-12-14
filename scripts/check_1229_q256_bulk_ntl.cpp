// Independent checks of the binary norms of all compact polynomials.
// c++ -O3 -std=c++17 -fopenmp scripts/check_1229_q256_bulk_ntl.cpp -lntl -lgmp
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include "q256_bulk_rows.hpp"
using namespace NTL;
using B = unsigned char;
using P = std::array<B,113>;
using Mask = uint64_t;
B table[256][256];

P multiply(const P& a,const P& b,int m,int n) {
    P out{};
    for(int i=0;i<=m;i++) if(a[i])
        for(int j=0;j<=n;j++) out[i+j]^=table[a[i]][b[j]];
    return out;
}

GF2X compact(uint32_t code, unsigned chart=0) {
    B a=code>>24,b=code>>16,c=code>>8,d=code;
    // U=b+dT+T^2, V=a+cT+T^3 realize the six minors.
    P u{b,d,1}, v{a,c,0,1};
    switch(chart) {
    case 0: break;
    case 1: u={b,1}; v={d,0,c,1}; break;
    case 2: u={1}; v={0,d,c,1}; break;
    case 3: u={c,1}; v={d,0,1}; break;
    case 4: u={1}; v={0,d,1}; break;
    default: throw std::runtime_error("invalid chart");
    }
    P h{1,1,1,0,0,1,1}, l{0,0,1};
    P h2=multiply(h,h,6,6), l2=multiply(l,l,2,2), hl=multiply(h,l,6,2);
    P f{};
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) {
        int lo=std::min(i,j),hi=std::max(i,j);
        B z=table[u[lo]][v[hi+1]]^table[u[hi+1]][v[lo]];
        if(i==1 && j==1) z^=table[u[0]][v[3]]^table[u[3]][v[0]];
        const P& basis=i==0 ? l2 : i==1 ? hl : h2;
        for(int k=0;k<=12;k++) f[k+j]^=table[z][basis[k]];
    }
    for(int n=14;n<=56;n*=2) {
        P g=f;
        for(int i=0;i<=n;i++)
            for(int j=0;j<n/14;j++) g[i]=table[g[i]][g[i]];
        f=multiply(f,g,n,n);
    }
    GF2X out;
    for(int j=0;j<=112;j++) {
        if(f[j]>1) throw std::runtime_error("coefficient outside binary field");
        if(f[j]) SetCoeff(out,j);
    }
    return out;
}

Mask bits(const GF2X& p) {
    if(deg(p)!=32) throw std::runtime_error("unsupported residual factor");
    Mask v=0;
    for(int i=32;i>=0;i--) v=2*v+IsOne(coeff(p,i));
    return v;
}
void strip_small(GF2X& f) {
    GF2X x(1,1), v=x;
    GF2XModulus mod(f);
    for(int i=1;i<=24;i++) {
        SqrMod(v,v,mod);
        if(i==16 || i==24) {
            GF2X g=GCD(f,v+x);
            if(deg(g)>0) {
                do {f/=g; g=GCD(f,g);} while(deg(g)>0);
            }
        }
    }
}

void check_equation(const Equation& row, unsigned chart=0) {
    GF2X f=compact(row.id,chart);
    constexpr int degrees[]={14,13,12,9,8};
    if(deg(f)!=8*degrees[chart] || !row.labels[0]) throw std::runtime_error("invalid compact polynomial");
    for(uint32_t h:row.labels) if(h) {
        GF2X t(32,1);
        for(int i=0;i<32;i++) if((h>>i)&1) SetCoeff(t,i);
        if(!IterIrredTest(t) || !divide(f,f,t)) throw std::runtime_error("invalid quartic");
    }
    if(!IsOne(f)) strip_small(f);
    if(!IsOne(f)) throw std::runtime_error("unsupported compact residual");
}

struct Row {Mask mask; uint32_t code; int level;};
void check(const std::vector<Row>& rows, const Row& row) {
    GF2X f=compact(row.code), t;
    if(deg(f)!=112) throw std::runtime_error("compact degree");
    for(int i=0;i<=32;i++) if((row.mask>>i)&1) SetCoeff(t,i);
    if(!IterIrredTest(t) || !divide(f,f,t)) throw std::runtime_error("target mismatch");
    while(divide(f,t)) f/=t;
    strip_small(f);
    if(IsOne(f)) return;
    if(row.level==1) throw std::runtime_error("unexpected extra factor");
    vec_pair_GF2X_long factors;
    CanZass(factors,f);
    for(long j=0;j<factors.length();j++) {
        auto h=bits(factors[j].a);
        auto it=std::lower_bound(rows.begin(),rows.end(),h,
            [](const Row& r,Mask m){return r.mask<m;});
        if(it==rows.end() || it->mask!=h || it->level>=row.level)
            throw std::runtime_error("missing earlier reduction");
    }
}
int main(int argc,char** argv) {
    bool completion=argc==3 && std::string(argv[1])=="--completion";
    if(!completion && argc!=4 && argc!=5) return 2;
    for(int i=0;i<256;i++) for(int j=0;j<256;j++) {
        unsigned p=0;
        for(int k=0;k<8;k++) if(i>>k&1) p^=j<<k;
        for(int k=14;k>=8;k--) if(p>>k&1) p^=0x11b<<(k-8);
        table[i][j]=p;
    }
    if(completion) {
        struct Extra {uint32_t chart; Equation row;};
        static_assert(sizeof(Extra)==20);
        std::vector<Extra> extra(1000542);
        std::ifstream in(argv[2],std::ios::binary);
        if(!in.read((char*)extra.data(),extra.size()*sizeof(Extra))||in.peek()!=EOF) return 3;
        long failed=0;
        #pragma omp parallel for schedule(dynamic,128) reduction(+:failed)
        for(size_t j=0;j<extra.size();j++) {
            try {check_equation(extra[j].row,extra[j].chart);}
            catch(const std::exception&) {++failed;}
        }
        if(failed) {std::cerr<<failed<<" invalid equations\n";return 8;}
        std::cout<<"Verified "<<extra.size()<<" supplementary equations\n";
        return 0;
    }
    std::vector<Row> rows;
    std::ifstream input(argv[1]);
    Row row;
    while(input>>row.mask>>row.code>>row.level) {
        if(row.mask>>32!=1 || (!rows.empty() && row.mask<=rows.back().mask)
           || row.level<1 || row.level>8) return 3;
        rows.push_back(row);
    }
    if(!input.eof() || rows.size()!=6318143) return 4;
    long failed=0;
    #pragma omp parallel for schedule(dynamic,128) reduction(+:failed)
    for(size_t i=0;i<rows.size();i++) {
        try {check(rows,rows[i]);}
        catch(const std::exception& e) {
            if(!failed) std::cerr<<rows[i].mask<<" "<<e.what()<<"\n";
            ++failed;
        }
    }
    if(failed) {std::cerr<<failed<<" rejected\n";return 5;}
    std::cout<<"Verified "<<rows.size()<<" reductions\n";
    if(argc==5) {
        auto equations=read_equations(argv[4]);
        #pragma omp parallel for schedule(dynamic,128) reduction(+:failed)
        for(size_t i=0;i<equations.size();i++) {
            try {check_equation(equations[i]);}
            catch(const std::exception&) {++failed;}
        }
        if(failed) {std::cerr<<failed<<" invalid equations\n";return 8;}
        std::cout<<"Verified "<<equations.size()<<" equations\n";
    }
    for(int i=2;i<=3;i++) {
        std::ifstream labels(argv[i]);
        Mask mask,last=0;
        long exponent;
        size_t j=0;
        long counts[9]={};
        while(labels>>mask>>exponent) {
            if(!exponent || mask<=last || mask>>32!=1) return 6;
            last=mask;
            while(j<rows.size() && rows[j].mask<mask) j++;
            counts[j<rows.size() && rows[j].mask==mask ? rows[j].level : 0]++;
        }
        if(!labels.eof()) return 7;
        for(auto n:counts) std::cout<<n<<" ";
        std::cout<<"\n";
    }
}
