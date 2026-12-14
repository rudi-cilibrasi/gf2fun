// g++ -O3 -std=c++17 -fopenmp scripts/check_1229_q256_quintic_sources.cpp -o quintics
// Test every affine normal form T^5+aT^3+bT^2+cT over the field modulo 0x11b.
#include <array>
#include <cstdio>
#include <algorithm>
using C=unsigned char;
C mul[256][256],inv[256];
using P=std::array<C,6>;
int deg(P v){for(int i=5;i>=0;i--)if(v[i])return i;return -1;}
// A reducible quintic has a linear or quadratic factor. Compute the
// gcd with T^(256^2)+T by modular squaring and Euclidean division.
bool irreducible(P f){
    P r={0,1};
    for(int k=1;k<=16;k++){
        C t[9]={};
        for(int i=0;i<5;i++) t[2*i]=mul[r[i]][r[i]];
        for(int i=8;i>=5;i--){
            auto w=mul[t[i]];
            for(int j=0;j<4;j++)t[i-5+j]^=w[f[j]];
        }
        std::copy(t,t+5,r.begin());
    }
    r[1]^=1;
    int n;
    while((n=deg(r))>0){
        for(int i=deg(f);i>=n;i--){
            auto w=mul[mul[f[i]][inv[r[n]]]];
            for(int j=0;j<=n;j++)f[i-n+j]^=w[r[j]];
        }
        std::swap(r,f);
    }
    return n==0;
}
// For fixed a,b mark every pair (c,d) making a linear or quadratic
// divisor. Reduction of T^5+aT^3+bT^2 mod T^2+uT+v fixes both c and d.
void mark_divisors(int a,int b,bool bad[256][256]){
    for(int u=0;u<256;u++){
        int u2=mul[u][u];
        int value=mul[u2][mul[u2][u] ^ mul[a][u] ^ b];
        for(int c=0;c<256;c++) bad[c][value ^ mul[c][u]]=true;
        for(int v=0;v<256;v++){
            int c=1,d=0;
            for(int k=2;k<=5;k++){
                int next=mul[c][u] ^ d;
                d=mul[c][v] ^ (k==2 ? a : k==3 ? b : 0);
                c=next;
            }
            bad[c][d]=true;
        }
    }
}

int main(){
    for(int a=0;a<256;a++)for(int b=0;b<256;b++){
        int v=0;
        for(int j=7;j>=0;j--)v=(v<<1)^(v&128?0x11b:0)^((a>>j&1)?b:0);
        mul[a][b]=v;
        if(v==1)inv[a]=b;
    }
    bool sub[256];
    for(int i=0;i<256;i++){
        int x=i;
        for(int j=0;j<4;j++) x=mul[x][x];
        sub[i]=x==i;
    }
    int counts[131072]={},large[131072]={};
    int errors=0;
    #pragma omp parallel for reduction(+:errors)
    for(int ab=0;ab<512;ab++){
        bool bad[256][256]={};
        C a=ab>>8,b=ab;
        mark_divisors(a,b,bad);
        for(int c=0;c<256;c++)for(int d=0;d<256;d++){
            int i=ab*256+c;
            bool good=irreducible({C(d),C(c),b,a,0,1});
            errors+=good==bad[c][d];
            if(!good) continue;
            counts[i]++;
            if(!sub[d]) large[i]++;
        }
    }
    if(errors) return 1;
    int best=0,restricted=0,n=0;
    for(int i=0;i<131072;i++){
        if(counts[i]<counts[best]) best=i;
        if(sub[i&255] && sub[(i>>8)&255]){
            n++;
            if(large[i]<large[restricted]) restricted=i;
        }
    }
    std::printf("all %d at %d %d %d\n",counts[best],best>>16,(best>>8)&255,best&255);
    std::printf("subfield %d forms, %d at %d %d %d\n",n,large[restricted],
                restricted>>16,(restricted>>8)&255,restricted&255);
    return counts[best]!=33 || large[restricted]!=32 || n!=512;
}
