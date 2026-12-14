// g++ -O3 -std=c++17 -mavx2 -mgfni -fopenmp scripts/check_1229_q256_bulk.cpp -o bulk
// Each vector lane is one cubic pencil over GF(256) with modulus 0x11b.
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
using Poly = std::array<Byte,15>;

Byte mul[256][256], inv[256];
int degree(const Poly &p) {
    for(int i=14;i>=0;--i) if(p[i]) return i;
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
            Byte r[23]={};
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
inline void batch(int a,int b,int c,int d,std::vector<Equation>& hits) {
    const V step=_mm256_setr_epi8(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
                                  16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31);
    V v=step^rep(d);
    V coord[]={times(rep(a),v)^rep(mul[b][c]),rep(a),rep(b),rep(c),v,rep(1)};
    // Coefficients of the six divided minors in lexicographic order.
    constexpr int masks[]={0x10,0x1bc,0x176d,0x338,0x2e5a,0x5054};
    V m[15]={},r[14]={},u[14],w[14];
    for(int j=0;j<6;j++) for(int i=0;i<=14;i++) if(masks[j]>>i&1) m[i]^=coord[j];
    r[8]=rep(1);
    for(int k=4;k<=32;k++) {
        V t[27]={};
        for(int i=0;i<14;i++) t[2*i]=times(r[i],r[i]);
        reduce(t,m);
        std::copy(t,t+14,r);
        if(k==16) std::copy(r,r+14,u);
        if(k==24) std::copy(r,r+14,w);
    }
    r[1]^=rep(1); u[1]^=rep(1); w[1]^=rep(1);
    V t[27]={};
    for(int i=0;i<14;i++) for(int j=0;j<14;j++) t[i+j]^=times(r[i],w[j]);
    reduce(t,m);
    V bad={};
    for(int i=0;i<14;i++) bad|=t[i];
    unsigned pass=_mm256_movemask_epi8(_mm256_cmpeq_epi8(bad,rep(0)));
    while(pass) {
        int lane=__builtin_ctz(pass);
        pass&=pass-1;
        Poly f={},g={},h={};
        for(int i=0;i<=14;i++) f[i]=reinterpret_cast<const Byte*>(m+i)[lane];
        for(int i=0;i<14;i++) {
            g[i]=reinterpret_cast<const Byte*>(r+i)[lane];
            h[i]=reinterpret_cast<const Byte*>(u+i)[lane];
        }
        Poly full=gcd(f,g), small=gcd(full,h);
        if(degree(full)==degree(small)) continue;
        Equation eq{(unsigned(a)<<24)|(b<<16)|(c<<8)|(d+lane),{}};
        separate(quotient(full,small),eq.labels);
        hits.push_back(eq);
    }
}
int main(int argc,char** argv) {
    if(argc!=2 && argc!=3) return 2;
    for(int a=0;a<256;a++) for(int b=0;b<256;b++) {
        int x=a,y=b,z=0;
        while(y) {
            if(y&1) z^=x;
            x=(x<<1)^((x&128)?0x11b:0);
            y>>=1;
        }
        mul[a][b]=z;
        if(z==1) inv[a]=b;
    }
    std::vector<int> reps;
    for(int a=0;a<256;a++) {
        int x=a,low=a;
        for(int i=1;i<=7;i++) {x=mul[x][x];low=std::min(low,x);}
        if(low==a) {
            int y=a;
            for(int i=0;i<4;i++) y=mul[y][y];
            if(y!=a) reps.push_back(a);
        }
    }
    if(reps.size()!=30) return 3;
    std::vector<std::vector<Equation>> partial(reps.size()*256);
    #pragma omp parallel for schedule(dynamic,4)
    for(int j=0;j<int(partial.size());j++) {
        for(int c=0;c<256;c++) for(int d=0;d<256;d+=32)
            batch(reps[j/256],j%256,c,d,partial[j]);
    }
    std::vector<Equation> eqs;
    for(auto& part:partial) eqs.insert(eqs.end(),part.begin(),part.end());
    if(argc==3) {
        std::ofstream stream(argv[2],std::ios::binary);
        stream.write(reinterpret_cast<const char*>(eqs.data()),eqs.size()*sizeof(Equation));
        if(!stream.flush()) return 5;
    }
    std::vector<uint32_t> ids;
    for(const auto& e:eqs) for(auto h:e.labels) if(h) ids.push_back(h);
    std::sort(ids.begin(),ids.end());
    ids.erase(std::unique(ids.begin(),ids.end()),ids.end());
    std::cout<<eqs.size()<<" equations on "<<ids.size()<<" labels\n";
    #pragma omp parallel for schedule(static)
    for(size_t j=0;j<eqs.size();j++)
        for(auto& h:eqs[j].labels) if(h)
            h=1+(std::lower_bound(ids.begin(),ids.end(),h)-ids.begin());
    std::vector<uint32_t> chosen(ids.size()+1), level(ids.size()+1);
    for(unsigned step=1;;step++) {
        size_t count=0;
        for(const auto& e:eqs) {
            uint32_t h=0;
            for(auto v:e.labels) if(v && (!level[v] || level[v]==step)) {
                if(h && h!=v) {h=0;break;}
                h=v;
            }
            if(h && !level[h]) {
                level[h]=step;
                chosen[h]=e.id;
                ++count;
            }
        }
        std::cout<<"round "<<step<<" new "<<count<<std::endl;
        if(!count) break;
    }
    std::ofstream out(argv[1]);
    for(size_t i=1;i<=ids.size();i++) if(level[i])
        out<<(1ULL<<32)+ids[i-1]<<' '<<chosen[i]<<' '<<level[i]<<'\n';
    if(!out.flush()) return 4;
}
