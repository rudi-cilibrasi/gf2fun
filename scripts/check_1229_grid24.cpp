// c++ -O3 -march=native -fopenmp -std=c++17 check_1229_grid24.cpp -o grid24
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr int n = 1229, width = 25, words = (n+63)/64;
using Element = std::array<Word, words>;
using Taps = std::array<int, 3>;

// Square modulo the sparse polynomial, reducing in blocks of at most
// n - c bits so every contribution lies below its source block.
Element square(const Element &x, Taps taps) {
    Word t[2*words+1]{};
    for (int i=0; i<words; ++i) {
        Word v=x[i];
        while (v) {
            int j=2*__builtin_ctzll(v);
            t[2*i+j/64] |= Word(1)<<(j%64);
            v &= v-1;
        }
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

void shift(Element &x, const Element &f) {
    Word carry=0;
    for (Word &v : x) {
        Word next=v>>63;
        v=(v<<1)|carry;
        carry=next;
    }
    if ((x[n/64]>>(n%64))&1)
        for (int i=0; i<words; ++i) x[i]^=f[i];
}

// Return the nullity on 0 <= i,j < width.
int nullity(const std::array<Element,width> &powers, const Element &f) {
    Element basis[width*width];
    int pivot[n]{}, rank=0;
    for (auto x : powers) {
        for (int i=0; i<width; ++i) {
            Element v=x;
            for (int k=0; k<words; ++k) {
                while (v[k]) {
                    int &p=pivot[64*k+__builtin_ctzll(v[k])];
                    if (!p) {
                        basis[rank]=v;
                        p=++rank;
                        goto inserted;
                    }
                    for (int l=k; l<words; ++l) v[l]^=basis[p-1][l];
                }
            }
            inserted:
            shift(x,f);
        }
    }
    return width*width-rank;
}

int main() {
    std::vector<Taps> rows;
    Taps a;
    while (std::cin>>a[0]>>a[1]>>a[2]) {
        if (!(0<a[0] && a[0]<a[1] && a[1]<a[2] && a[2]<n)) return 1;
        rows.push_back(a);
    }
    if (!std::cin.eof()) return 1;
    #pragma omp parallel for schedule(dynamic,32)
    for (int i=0; i<int(rows.size()); ++i) {
        auto taps=rows[i];
        Element f{};
        for (int j : {0,taps[0],taps[1],taps[2],n}) f[j/64]|=Word(1)<<(j%64);
        std::array<Element,width> powers{};
        for (int j=0; j<width; ++j) powers[j][0]=Word(1)<<j;
        for (int k=1; k<=12; ++k) {
            for (auto &v : powers) v=square(v,taps);
            if (k<7) continue;
            int d=nullity(powers,f);
            if (d) {
                #pragma omp critical
                std::cout<<i<<' '<<k<<' '<<d<<std::endl;
            }
        }
    }
    std::cout<<"TOTAL "<<rows.size()<<std::endl;
}
