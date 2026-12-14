// g++ -std=c++17 -O3 -fopenmp scripts/check_1229_q256_forest.cpp -o forest
// Arguments: all equations, solved labels, product labels, Seroussi labels.
// Optional fifth path receives nonzero row adjustments for all three minima.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include "q256_bulk_rows.hpp"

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
void require(bool ok) { if(!ok) throw std::runtime_error("forest check failed"); }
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
struct Tree {
    int n=1,leaves=0;
    U row[14]={}, parent[14]={}, edge[14]={}, owner[14]={}, leaf[14]={};
    Weight base[14]={};
    int sign[14]={1};

    // Parameterize row shifts as base[i] + sign[i]*color[i].
    // Shared labels vanish precisely when the endpoint colors agree.
    void solve(const std::vector<Equation>& eqs,const std::vector<Weight>& w,
               Counts& saved,std::ofstream& out,int mode) const {
        Weight demand[14],best[14]={};
        int original=0;
        for(int i=1;i<n;i++) original+=w[edge[i]].project(mode).nonzero();
        for(int i=0;i<leaves;i++) {
            int j=owner[i];
            auto e=w[leaf[i]].project(mode);
            original+=e.nonzero();
            auto z=e+base[j].project(mode);
            demand[i]=sign[j]==1 ? -z : z;
        }
        if(!original) return;
        int minimum=original+1;
        for(unsigned cut=0;cut<(1U<<(n-1));cut++) {
            int cost=__builtin_popcount(cut);
            if(cost>=minimum) continue;
            int block[14]={},freq[14]={};
            Weight color[14]={};
            for(int j=1;j<n;j++) block[j]=(cut>>(j-1)&1)?j:block[parent[j]];
            cost+=leaves;
            for(int i=0;i<leaves;i++) {
                int b=block[owner[i]], hits=1;
                for(int k=0;k<i;k++)
                    hits+=block[owner[k]]==b && demand[i]==demand[k];
                if(hits>freq[b]) {
                    cost-=hits-freq[b];
                    freq[b]=hits;
                    color[b]=demand[i];
                }
            }
            if(cost<minimum) {
                minimum=cost;
                for(int j=0;j<n;j++) {
                    Weight t=color[block[j]];
                    best[j]=base[j].project(mode)+(sign[j]==1?t:-t);
                }
            }
        }
        // Recount the realized support directly in the original coordinates.
        int realized=0;
        for(int j=1;j<n;j++)
            realized+=(w[edge[j]].project(mode)+best[j]+best[parent[j]]).nonzero();
        for(int j=0;j<leaves;j++)
            realized+=(w[leaf[j]].project(mode)+best[owner[j]]).nonzero();
        require(realized==minimum && minimum<=original);
        saved.c[mode]+=original-minimum;
        if(out.is_open() && original>minimum)
            for(int j=0;j<n;j++) if(best[j].nonzero())
                out<<mode<<' '<<eqs[row[j]].id<<' '<<best[j].x<<' '<<best[j].y<<'\n';
    }
};

int main(int argc,char** argv) {
    if(argc!=5 && argc!=6) return 2;
    std::ofstream out;
    if(argc==6) {
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.open(argv[5]);
    }
    auto eqs=read_equations(argv[1]);
    std::vector<U> masks{0};
    for(const auto& r:eqs) for(auto h:r.labels) if(h) masks.push_back(h);
    std::sort(masks.begin(),masks.end());
    masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
    require(masks.size()==20023452);
    std::vector<unsigned char> solved(masks.size());
    std::ifstream solutions(argv[2]);
    uint64_t mask;
    size_t idx=0,reduced=0;
    U code,level;
    while(solutions>>mask>>code>>level) {
        while(idx<masks.size() && masks[idx]<U(mask)) idx++;
        require(idx<masks.size() && (mask>>32)==1 && masks[idx]==U(mask) && !solved[idx]);
        solved[idx]=1;
        reduced++;
    }
    require(solutions.eof() && reduced==6318143);
    std::vector<Weight> w(masks.size());
    LabelStream a(argv[3]), b(argv[4]);
    Counts original,remaining,saved;
    idx=1;
    while(a.mask!=UINT64_MAX || b.mask!=UINT64_MAX) {
        mask=std::min(a.mask,b.mask);
        Weight value{a.take(mask),b.take(mask)};
        original.add(value);
        while(idx<masks.size() && masks[idx]<U(mask)) idx++;
        if(idx<masks.size() && masks[idx]==U(mask)) {
            if(solved[idx]) continue;
            w[idx]=value;
        }
        remaining.add(value);
    }
    original.print("original");
    remaining.print("after-singletons");
    #pragma omp parallel for schedule(static)
    for(size_t j=0;j<eqs.size();j++) for(U& v:eqs[j].labels) if(v) {
        v=std::lower_bound(masks.begin(),masks.end(),v)-masks.begin();
        if(solved[v]) v=0;
    }
    // At most two incident equations. XOR recovers the other row index.
    std::vector<U> other(masks.size());
    std::vector<unsigned char> degree(masks.size()),seen(eqs.size());
    I sizes[4]={},histogram[15]={};
    for(U i=0;i<eqs.size();i++) {
        int count=0;
        for(U v:eqs[i].labels) if(v) {
            require(++degree[v]<=2);
            other[v]^=i;
            ++count;
        }
        require(count!=1);
        sizes[count]++;
        if(!count) seen[i]=1;
    }
    I private_count=0,shared_count=0;
    for(size_t j=1;j<masks.size();j++) {
        require(solved[j] || degree[j]);
        private_count+=degree[j]==1;
        shared_count+=degree[j]==2;
    }
    std::cout<<"rows "<<sizes[2]<<" "<<sizes[3]<<" labels "<<private_count<<" "<<shared_count<<"\n";
    for(U i=0;i<eqs.size();i++) if(!seen[i]) {
        Tree t;
        t.row[0]=i;
        seen[i]=1;
        for(int j=0;j<t.n;j++) {
            U r=t.row[j];
            for(U v:eqs[r].labels) if(v) {
                if(degree[v]==1) {
                    require(t.leaves<14);
                    t.owner[t.leaves]=j;
                    t.leaf[t.leaves++]=v;
                } else if(v!=t.edge[j]) {
                    U s=other[v]^r;
                    require(!seen[s] && t.n<14);
                    seen[s]=1;
                    int k=t.n++;
                    t.parent[k]=j;
                    t.row[k]=s;
                    t.edge[k]=v;
                    t.sign[k]=-t.sign[j];
                    t.base[k]=-(w[v]+t.base[j]);
                }
            }
        }
        int length=t.leaves+t.n-1;
        require(length<=14 && t.leaves>=2);
        histogram[length]++;
        for(int mode=0;mode<3;mode++) t.solve(eqs,w,saved,out,mode);
    }
    if(out.is_open()) out.close();
    for(int i=2;i<=14;i++) std::cout<<"size "<<i<<" "<<histogram[i]<<"\n";
    saved.print("saved");
    for(int i=0;i<3;i++) remaining.c[i]-=saved.c[i];
    remaining.print("minimum");
}
