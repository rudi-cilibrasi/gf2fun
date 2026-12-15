#ifdef __BMI2__
#include <immintrin.h>
#endif
// c++ -O3 -march=native -fopenmp -std=c++17 check_1229_all_shifts.cpp -o all_shifts
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
#ifdef SHIFT_SIX_24
constexpr int width=25, last_shift=6, filter_words=11;
#else
constexpr int width=20, last_shift=614, filter_words=7;
#endif
constexpr int n=1229, words=(n+63)/64;
using Element = std::array<Word, words>;
using Taps = std::array<int, 3>;

// Square modulo the sparse polynomial, reducing in blocks of at most
// n - c bits so every contribution lies below its source block.
Element square(const Element &x, Taps taps) {
    Word t[2*words+1]{};
    for (int i=0; i<words; ++i) {
#ifdef __BMI2__
        t[2*i]=_pdep_u64(x[i],0x5555555555555555ULL);
        t[2*i+1]=_pdep_u64(x[i]>>32,0x5555555555555555ULL);
#else
        Word v=x[i];
        while (v) {
            int j=2*__builtin_ctzll(v);
            t[2*i+j/64] |= Word(1)<<(j%64);
            v &= v-1;
        }
#endif
    }
    for (int hi=2*n-1; hi>n;) {
        int lo=std::max({n,hi-(n-taps[2]),(hi-1)/64*64});
        Word v=t[lo/64]>>(lo%64);
        t[lo/64] ^= v<<(lo%64);
        if (v) for (int a : {0,taps[0],taps[1],taps[2]}) {
            int j=lo-n+a;
            t[j/64] ^= v<<(j%64);
            if (j%64) t[j/64+1] ^= v>>(64-j%64);
        }
        hi=lo;
    }
    Element r;
    std::copy_n(t,words,r.begin());
    return r;
}

// Columns are represented by chains v,Tv,...,T^(b-1)v. Each pivot
// consumes just the first column of a longest eligible chain.
template<int W>
int deficit(const std::array<Element,width>& powers, const Element& f) {
    Word a[width+1][W]{};
    int b[width+1];
    int remaining=width*width+width-1;
    for (int i=0;i<=width;++i) {
        b[i]=width-(i==width);
        const auto &v=i==width?f:powers[i];
        std::copy_n(v.begin(),std::min(W,words),a[i]);
    }
    for (int k=0;k<W && remaining;k++) {
        for (int bit=0;bit<64 && remaining;bit++) {
            Word mask=Word(1)<<bit;
            int best=0;
            unsigned active=0;
            for (int j=0;j<=width;++j) {
                int hit=(a[j][k]&mask)!=0;
                active |= unsigned(hit)<<j;
                best=std::max(best,hit*(32*b[j]+j));
            }
            if (!active) continue;
            int p=best%32;
            active^=1u<<p;
            while (active) {
                int j=__builtin_ctz(active);
                for (int l=k;l<W;++l) a[j][l]^=a[p][l];
                active &= active-1;
            }
            if (--b[p]) {
                for (int l=W-1;l>k;--l) a[p][l]=(a[p][l]<<1)|(a[p][l-1]>>63);
                a[p][k]<<=1;
            }
            else for(int l=k;l<W;++l) a[p][l]=0;
            --remaining;
        }
    }
    return remaining;
}

int nullity(const std::array<Element,width> &powers, const Element &f) {
    if (!deficit<filter_words>(powers,f)) return 0;
    return deficit<20>(powers,f);
}
int main() {
    std::vector<Taps> rows;
    Taps a;
    while (std::cin>>a[0]>>a[1]>>a[2]) {
        if (!(0<a[0] && a[0]<a[1] && a[1]<a[2] && a[2]<n)) return 1;
        rows.push_back(a);
    }
    if (!std::cin.eof()) return 1;
    int done=0;
    #pragma omp parallel for schedule(dynamic,8)
    for (int i=0; i<int(rows.size()); ++i) {
        auto taps=rows[i];
        Element f{};
        for (int j : {0,taps[0],taps[1],taps[2],n}) f[j/64]|=Word(1)<<(j%64);
        std::array<Element,width> powers{};
        for (int j=0; j<width; ++j) powers[j][0]=Word(1)<<j;
        for (int k=1; k<=last_shift; ++k) {
            for (auto &v : powers) v=square(v,taps);
            if (k<6) continue;
            int d=nullity(powers,f);
            if (d) {
                #pragma omp critical
                std::cout<<i<<' '<<k<<' '<<d<<std::endl;
            }
        }
        #pragma omp critical
        {
            ++done;
            if (done%1000==0) std::cerr<<done<<std::endl;
        }
    }
    std::cout<<"TOTAL "<<rows.size()<<std::endl;
}
