// g++ -std=c++17 -O3 -fopenmp scripts/check_1229_q256_components.cpp -o components
// Arguments: equations solutions product.txt seroussi.txt extra-rows newly-solved changes
#include <algorithm>
#include <array>
#include <sstream>
#include "q256_bulk_rows.hpp"
#include "q256_weights.hpp"

struct Component {
    int n=0, m=0;
    U label[16],row[16];
    I data[16][18]={};
    // Rows of this small matrix correspond to labels. Columns are shifts
    // followed by the two input weights. Choose independent label equations.
    int eliminate(unsigned allowed,Counts& cost) const {
        I t[16][18];
        for(int i=0;i<n;i++) std::copy_n(data[i],m+2,t[i]);
        unsigned pivots=0;
        I scale=1;
        for(int j=0;j<m;j++) {
            int h=0;
            while(h<n && (!(allowed>>h&1) || (pivots>>h&1) || !t[h][j])) h++;
            if(h==n) continue;
            pivots|=1U<<h;
            I p=t[h][j];
            require(p>=-2187 && p<=2187);
            for(int i=0;i<n;i++) if(!(pivots>>i&1)) {
                auto a=t[i][j];
                for(int k=j+1;k<m+2;k++) {
                    __int128 v=__int128(p)*t[i][k]-__int128(a)*t[h][k];
                    require(v%scale==0 && v/scale>-(I(1)<<56) && v/scale<(I(1)<<56));
                    t[i][k]=v/scale;
                }
            }
            scale=p;
        }
        for(int i=0;i<n;i++) if(!(pivots>>i&1)) cost.add({t[i][m],t[i][m+1]});
        return __builtin_popcount(pivots);
    }
    int optimize(Counts& saved,std::ofstream& out) const {
        Counts old;
        for(int i=0;i<n;i++) old.add({data[i][m],data[i][m+1]});
        Counts scratch;
        int rank=eliminate((1U<<n)-1,scratch);
        if(!old.c[2]) return rank;
        Counts best=old;
        unsigned basis[3]={};
        for(unsigned set=1;set<(1U<<n);set++) {
            if(__builtin_popcount(set)!=rank) continue;
            Counts cost;
            if(eliminate(set,cost)!=rank) continue;
            for(int k=0;k<3;k++) if(cost.c[k]<best.c[k]) {
                basis[k]=set;
                best.c[k]=cost.c[k];
            }
        }
        for(int k=0;k<3;k++) if(basis[k]) {
            saved.c[k]+=old.c[k]-best.c[k];
            out<<row[0]<<" "<<k<<" "<<basis[k]<<"\n";
        }
        return rank;
    }
};

int main(int argc,char** argv) {
    if(argc!=8) return 2;
    // Read the original three-label binary format unchanged. New compact
    // polynomials can have as many as five quartics, with multiplicity.
    struct WideEquation { U labels[5]; };
    std::vector<WideEquation> eqs;
    {
        auto base=read_equations(argv[1]);
        eqs.reserve(base.size()+120000);
        for(const auto& e:base)
            eqs.push_back({e.labels[0],e.labels[1],e.labels[2],0,0});
    }
    size_t old_count=eqs.size();
    std::ifstream extra(argv[5]);
    std::string line;
    while(std::getline(extra,line)) {
        std::istringstream tokens(line);
        uint64_t v;
        for(int j=0;j<3;j++) require(bool(tokens>>v));
        WideEquation e{};
        int n=0;
        while(tokens>>v) {
            require(n<5 && (v>>32)==1 && (v&1));
            e.labels[n++]=v;
        }
        require(n>0 && tokens.eof());
        eqs.push_back(e);
    }
    const auto added=eqs.size()-old_count;
    require(extra.eof() && (added==49253 || added==104975 || added==106366 ||
                            added==1032873 || added==1106908));
    std::vector<U> masks{0};
    for(const auto& r:eqs) for(U h:r.labels) if(h) masks.push_back(h);
    std::sort(masks.begin(),masks.end());
    masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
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
    #pragma omp parallel for schedule(static)
    for(size_t j=0;j<eqs.size();j++) for(U& v:eqs[j].labels) if(v)
        v=std::lower_bound(masks.begin(),masks.end(),v)-masks.begin();

    std::ofstream additions(argv[6]),out(argv[7]);
    for(int round=1;;round++) {
        int count=0;
        for(U j=0;j<eqs.size();j++) {
            U single=0;
            for(U& v:eqs[j].labels) if(v) {
                if(solved[v]) v=0;
                else if(!single || single==v) single=v;
                else single=UINT32_MAX;
            }
            if(single && single!=UINT32_MAX) {
                additions<<((1ULL<<32)|masks[single])<<" "<<j<<"\n";
                solved[single]=2;
                count++;
            }
        }
        std::cout<<"round "<<round<<" "<<count<<"\n";
        reduced+=count;
        if(!count) break;
    }
    require(bool(additions.flush()));
    std::vector<Weight> w(masks.size());
    LabelStream a(argv[3]),b(argv[4]);
    Counts remaining,new_hits,saved;
    idx=1;
    while(a.mask!=UINT64_MAX || b.mask!=UINT64_MAX) {
        mask=std::min(a.mask,b.mask);
        Weight value{a.take(mask),b.take(mask)};
        while(idx<masks.size() && masks[idx]<U(mask)) idx++;
        if(idx<masks.size() && masks[idx]==U(mask)) {
            if(solved[idx]==2) new_hits.add(value);
            if(solved[idx]) continue;
            w[idx]=value;
        }
        remaining.add(value);
    }
    new_hits.print("additional-individual");
    remaining.print("remaining");
    std::vector<std::array<U,8>> adjacent(masks.size());
    std::vector<unsigned char> degree(masks.size()),seen(eqs.size());
    for(U i=0;i<eqs.size();i++) {
        int count=0;
        for(U v:eqs[i].labels) if(v) {
            if(degree[v] && adjacent[v][degree[v]-1]==i) continue;
            require(degree[v]<8);
            adjacent[v][degree[v]++]=i;
            count++;
        }
        require(count!=1);
        if(!count) seen[i]=1;
    }
    long components=0,cyclic=0,rank=0,rows=0,largest=0;
    for(U i=0;i<eqs.size();i++) if(!seen[i]) {
        Component t;
        int incidences=0;
        uint64_t norm_product=1;
        t.row[t.m++]=i;
        seen[i]=1;
        for(int j=0;j<t.m;j++) {
            unsigned norm2=0;
            for(U v:eqs[t.row[j]].labels) if(v) {
                int h=0;
                while(h<t.n && t.label[h]!=v) h++;
                if(h==t.n) {
                    require(t.n<16);
                    t.label[t.n++]=v;
                    for(int k=0;k<degree[v];k++) {
                        U s=adjacent[v][k];
                        if(seen[s]) continue;
                        require(t.m<16);
                        seen[s]=1;
                        t.row[t.m++]=s;
                    }
                }
                if(!t.data[h][j]) incidences++;
                norm2+=2*t.data[h][j]+1;
                t.data[h][j]++;
            }
            norm_product*=norm2;
            require(norm_product<=2187U*2187U);
            if(added>106366) require(norm_product<=5832);
        }
        for(int h=0;h<t.n;h++) {
            t.data[h][t.m]=w[t.label[h]].x;
            t.data[h][t.m+1]=w[t.label[h]].y;
        }
        rank+=t.optimize(saved,out);
        rows+=t.m;
        components++;
        cyclic+=incidences>=t.m+t.n;
        largest=std::max(largest,long(t.n));
    }
    require(bool(out.flush()));
    std::cout<<"components "<<components<<" cyclic "<<cyclic<<" largest "<<largest<<"\n";
    std::cout<<"rows "<<rows<<" rank "<<rank<<" total "<<rank+reduced<<"\n";
    saved.print("saved");
    for(int i=0;i<3;i++) remaining.c[i]-=saved.c[i];
    remaining.print("minimum");
}
