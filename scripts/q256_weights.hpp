#pragma once
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>

using U=uint32_t;
using I=int64_t;
struct Weight {
    I x,y;
    bool operator==(Weight b) const {return x==b.x && y==b.y;}
    bool nonzero() const {return x || y;}
    Weight operator+(Weight b) const {return {x+b.x,y+b.y};}
    Weight operator-() const {return {-x,-y};}
    Weight project(int mode) const {return {mode==1?0:x,mode==0?0:y};}
};
inline void require(bool ok) { if(!ok) throw std::runtime_error("invalid degree-32 reduction"); }
struct Counts {
    I c[3]={};
    void add(Weight w) {
        c[0]+=w.x!=0;
        c[1]+=w.y!=0;
        c[2]+=w.nonzero();
    }
    void print(const char* label) const {
        std::cout<<label<<" "<<c[0]<<" "<<c[1]<<" "<<c[2]<<"\n";
    }
};
struct LabelStream {
    std::ifstream in;
    uint64_t mask=0;
    I exponent=0;
    explicit LabelStream(const char* path):in(path) {advance();}
    void advance() {
        uint64_t next;
        if(!(in>>next)) {
            require(in.eof());
            mask=UINT64_MAX;
            return;
        }
        require((next>>32)==1 && next>mask && (in>>exponent) && exponent &&
                -(1LL<<40)<exponent && exponent<(1LL<<40));
        mask=next;
    }
    I take(uint64_t h) {
        if(mask!=h) return 0;
        I value=exponent;
        advance();
        return value;
    }
};
