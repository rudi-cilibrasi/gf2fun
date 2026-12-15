// c++ -O3 -std=c++17 check_1229_six_pencils.cpp -o pencils
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Word=std::uint32_t;
int degree(Word x) {return x ? 31-__builtin_clz(x) : -1;}
Word product(Word a,Word b) {
    Word v=0;
    for(; b; b &= b-1) v^=a<<__builtin_ctz(b);
    return v;
}
Word common(Word a, Word b) {
    while(b) {
        if(degree(a)<degree(b)) std::swap(a,b);
        if(!b) break;
        a^=b<<(degree(a)-degree(b));
    }
    return a;
}

struct Test {
    static constexpr int length=64;
    Word c[25]{}, mul[25][64]{}, d[length]{};
    int b=0, dim=0, width=0, lead=0;
    std::vector<int> active;

    explicit Test(const std::vector<Word>& rows) {
        b=int(rows.size())-1;
        dim=25-b;
        width=1<<dim;
        for(int j=0;j<=b;++j)
            for(int i=0;i<=24;++i)
                c[i]|=((rows[j]>>i)&1)<<j;
        lead=degree(c[0]);
        if(lead<0) std::abort();
        for(int i=0;i<=24;++i) if(c[i]) {
            if(i) active.push_back(i);
            for(int k=0;k<width;++k) mul[i][k]=product(c[i],k);
        }
    }

    // Projection along the multiples of c[0] with multiplier degree < dim.
    Word reduce(Word& w) const {
        Word q=0;
        for(int k=dim-1;k>=0;--k) if((w>>(lead+k))&1) {
            q|=1u<<k;
            w^=c[0]<<k;
        }
        return q;
    }
    Word next(int i) const {
        Word w=0;
        for(int j:active) {
            if(j>i) break;
            w^=mul[j][d[i-j]];
        }
        return w;
    }
    void run(int id) {
        for(d[0]=1; d[0]<Word(width); ++d[0]) {
            Word u=mul[0][d[0]], v0=0;
            int j=1;
            for(;j<=24;++j) {
                v0=next(j);
                d[j]=reduce(v0);
                if(v0) break;
            }
            if(!v0) continue;
            Word q=d[j];
            for(int k=0;k<width;++k) {
                Word v=v0^mul[0][k];
                // Choose one of V and V+U, and require reduced fractions.
                if(v>(v^u) || std::max(degree(u),degree(v))<b || common(u,v)!=1) continue;
                d[j]=q^k;
                int i=j+1;
                for(;i<length;++i) {
                    Word w=next(i);
                    d[i]=reduce(w);
                    if(w==v0) d[i]^=k;
                    else if(w) break;
                }
                if(i==length) std::cout<<id<<' '<<u<<' '<<v<<'\n';
            }
        }
    }
};

int main() {
    std::string line;
    while(std::getline(std::cin,line)) {
        std::istringstream in(line);
        int id;
        if(!(in>>id)) return 1;
        std::vector<Word> rows;
        Word x;
        while(in>>x) {
            if(x>>25) return 1;
            rows.push_back(x);
        }
        if(!in.eof() || rows.size()<20 || rows.size()>25 || !rows.back()) return 1;
        Test(rows).run(id);
    }
}
