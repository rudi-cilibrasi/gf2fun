// c++ -O3 -march=native -fopenmp -std=c++17 check_1229_all_grids.cpp -lntl -lgf2x -lgmp
#include <NTL/GF2X.h>
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace NTL;
using Word = std::uint64_t;
using Taps = std::array<int,3>;
constexpr int N=1229, H=12, W=H+1;
static_assert(NTL_BITS_PER_LONG==64);
using Powers = std::array<GF2X,W>;

Word window(const GF2X& x, int pos) {
    int i=pos/64, k=pos%64;
    Word lo=i<x.xrep.length()?x.xrep[i]:0;
    Word hi=i+1<x.xrep.length()?x.xrep[i+1]:0;
    return k? (lo>>k)|(hi<<(64-k)):lo;
}

struct Series {
    Word a,b,c;
    void shift() {
        c=(c<<1)|(b>>63);
        b=(b<<1)|(a>>63);
        a<<=1;
    }
};

// Eliminate successive coefficients of a relation of degree <= H.
// An active row of cost d admits shifts 0..H-d.
bool possible(const Powers& v, int pos) {
    Series s[W];
    int cost[W]{};
    s[0]={1,0,0};
    for(int i=1;i<W;++i)
        s[i]={window(v[i],pos), window(v[i],pos+64), window(v[i],pos+128)};
    int count=W;
    for(int word=0;word<3;++word) {
        for(Word bit=1;bit;bit<<=1) {
            int pivot=-1, best=W;
            for(int i=0;i<count;++i) if((s[i].a & bit) && cost[i]<best) {
                best=cost[i];
                pivot=i;
            }
            if(pivot<0) continue;
            Series p=s[pivot];
            for(int i=0;i<count;++i) {
                Word mask=-Word(bool(s[i].a & bit));
                s[i].a^=p.a&mask;
                s[i].b^=p.b&mask;
                s[i].c^=p.c&mask;
            }
            if(best==H) {
                if(--count==0) return false;
                s[pivot]=s[count];
                cost[pivot]=cost[count];
            } else {
                p.shift();
                s[pivot]=p;
                ++cost[pivot];
            }
        }
        for(int i=0;i<count;++i) s[i]={s[i].b,s[i].c,0};
    }
    return true;
}

int nullity(const Powers& v,const GF2X& f) {
    std::array<GF2X,N> pivots;
    int loss=0;
    for(const GF2X& y:v) {
        GF2X x=y;
        for(int i=0;i<W;++i) {
            GF2X t=x;
            while(!IsZero(t) && !IsZero(pivots[deg(t)])) t+=pivots[deg(t)];
            if(IsZero(t)) ++loss;
            else pivots[deg(t)]=t;
            x<<=1;
            if(deg(x)==N) x+=f;
        }
    }
    return loss;
}

// Squaring in blocks bounded by the distance to the highest tap.
void square(GF2X& x, Taps t, const GF2XModulus& mod) {
#ifdef __BMI2__
    if(N-t[2]>=64) {
        constexpr Word even=0x5555555555555555ULL;
        Word buf[41]{};
        for(int i=0;i<x.xrep.length();++i) {
            Word a=x.xrep[i];
            buf[2*i]=_pdep_u64(a,even);
            buf[2*i+1]=_pdep_u64(a>>32,even);
        }
        for(int k=38;k>=19;--k) {
            int pos=std::max(N,k*64);
            Word v=buf[k]>>(pos%64);
            buf[k]^=v<<(pos%64);
            for(int u:{0,t[0],t[1],t[2]}) {
                int j=pos-N+u;
                buf[j/64]^=v<<(j%64);
                if(j%64) buf[j/64+1]^=v>>(64-j%64);
            }
        }
        x.xrep.SetLength(20);
        for(int k=0;k<20;++k) x.xrep[k]=buf[k];
        x.normalize();
        return;
    }
#endif
    SqrMod(x,x,mod);
}

int main() {
    std::vector<Taps> rows;
    Taps a;
    while(std::cin>>a[0]>>a[1]>>a[2]) {
        if(!(0<a[0] && a[0]<a[1] && a[1]<a[2] && a[2]<N)) return 1;
        rows.push_back(a);
    }
    if(!std::cin.eof()) return 1;
    long long tested=0, exact=0;
    #pragma omp parallel for schedule(dynamic,4) reduction(+:tested,exact)
    for(int idx=0;idx<int(rows.size());++idx) {
        auto t=rows[idx];
        if(N-t[2]<t[0]) t={N-t[2],N-t[1],N-t[0]};
        int gap=0,last=0,pos=0;
        GF2X f(0,1);
        for(int x:{t[0],t[1],t[2],N}) {
            SetCoeff(f,x);
            if(x-last>gap) {gap=x-last; pos=x-192;}
            last=x;
        }
        if(gap<=192+H) std::abort();
        GF2XModulus mod(f);
        Powers v;
        for(int i=0;i<W;++i) SetCoeff(v[i],i);
        GF2X reference(1,1);
        for(int k=1;k<=N/2;++k) {
            for(int i=1;i<=H;++i) {
                if(2*i<=H) v[i]=v[2*i];
                else square(v[i],t,mod);
            }
            if(idx%257==0) {
                SqrMod(reference,reference,mod);
                GF2X x(0,1);
                for(int i=1;i<=H;++i) {
                    MulMod(x,x,reference,mod);
                    if(x!=v[i]) std::abort();
                }
            }
            if(k<7) continue;
            ++tested;
            if(!possible(v,pos)) continue;
            ++exact;
            int d=nullity(v,f);
            if(d) {
                #pragma omp critical
                std::cout<<idx<<' '<<k<<' '<<d<<std::endl;
            }
        }
    }
    std::cout<<"TOTAL "<<rows.size()<<' '<<tested<<' '<<exact<<std::endl;
}
