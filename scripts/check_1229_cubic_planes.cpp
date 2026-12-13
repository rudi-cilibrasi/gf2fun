// Count smooth affine lines and their incidences with irreducible cubics.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
constexpr int q=1024, N=q*q;
static unsigned short mul[q][q], inv[q], dual[q];
static int prod(int a,int b){return mul[a][b];}
static void init(){
    for(int a=0;a<q;a++)for(int b=0;b<q;b++){
        int r=0;
        for(int i=9;i>=0;--i){
            r*=2;
            if(r>=q)r^=0x409;
            if((b>>i)&1)r^=a;
        }
        mul[a][b]=r;
        if(r==1)inv[a]=b;
        if((r&1) && b && !(b&(b-1)))dual[a]^=b;
    }
}
static void walsh(int *a){
    for(int d=1;d<q;d*=2)for(int i=0;i<q;i+=2*d)
        for(int j=i;j<i+d;++j){
            int x=a[j],y=a[j+d]; a[j]=x+y;a[j+d]=x-y;
        }
}
// At (a,b) count all marked lines b=m*a+n.
static void radon(vector<int>& lines){
    vector<int> tmp(N);
    for(int m=0;m<q;m++)walsh(&lines[m*q]);
    for(int s=0;s<q;s++){
        int *row=&tmp[s*q];
        for(int m=0;m<q;m++)row[m]=lines[m*q+dual[s]];
        walsh(row);
    }
    for(int a=0;a<q;a++){
        int *row=&lines[a*q];
        for(int s=0;s<q;s++)row[dual[s]]=tmp[s*q+dual[prod(s,a)]];
        walsh(row);
        for(int b=0;b<q;b++){
            assert(row[b]%q==0);row[b]/=q;
        }
    }
}
using Poly=array<int,5>;
static pair<int,int> reduce(const Poly& p,int z,int y,int z2,int z3,int yz,int tail){
    return {p[0]^prod(p[2],y)^prod(p[3],yz)^prod(p[4],tail),
            p[1]^prod(p[2],z)^prod(p[3],z2^y)^prod(p[4],z3)};
}
using Stats=array<long long,11>;
static Stats run(bool avoid,int t,const array<Poly,3>& basis,const vector<pair<int,int>>& targets){
    vector<int> lines(N);
    int count=0;
    for(int z=0;z<q;z++){
        int z2=prod(z,z),z3=prod(z,z2);
        for(int y=0;y<q;y++){
            int yz=prod(z,y),tail=prod(y,z2^y);
            auto [a,b]=reduce(basis[0],z,y,z2,z3,yz,tail);
            auto [c,d]=reduce(basis[1],z,y,z2,z3,yz,tail);
            auto [e,f]=reduce(basis[2],z,y,z2,z3,yz,tail);
            int delta=prod(a,d)^prod(b,c);
            if(!delta)continue;
            int m=prod(prod(e,d)^prod(f,c),inv[delta]);
            int n=prod(prod(a,f)^prod(b,e),inv[delta]);
            count+=1-lines[m*q+n];lines[m*q+n]=1;
        }
    }
    if(avoid)for(auto [a,b]:targets)
        for(int m=0;m<q;m++)lines[m*q+(prod(m,a)^b)]=0;
    vector<int> private_lines;
    if(!avoid && !targets.empty()){
        private_lines=lines;
        for(auto [a,b]:targets)for(int m=0;m<q;m++)
            private_lines[m*q+(prod(m,a)^b)]++;
        // An unmarked line meeting two targets must not be counted.
        for(int j=0;j<N;j++)private_lines[j]=lines[j] && private_lines[j]==2;
        radon(private_lines);
    }
    int direct=0;
    for(int m=0;m<q;m++)direct+=lines[m*q+(812^prod(37,m))];
    radon(lines);
    assert(lines[37*q+812]==direct);
    vector<unsigned char> reducible(N);
    for(int z=0;z<q;z++){
        if(t==z){fill_n(&reducible[t*q],q,1);continue;}
        int slope=prod(z^713,z^879);
        if(t<q)slope=prod(slope,inv[t^z]);
        for(int a=0;a<q;a++)reducible[a*q+prod(slope,a^z)]=1;
    }
    if(avoid)for(auto [a,b]:targets){
        assert(!reducible[a*q+b] && lines[a*q+b]==0);
        reducible[a*q+b]=1;
    }
    long long square=0;
    int cols=0,lo=q,hi=0,total=0;
    for(int i=0;i<N;i++)if(!reducible[i]){
        square+=lines[i]*lines[i];
        ++cols;lo=min(lo,lines[i]);hi=max(hi,lines[i]);total+=lines[i];
    }
    long long ts=0,ts2=0,unique=0;
    int least=avoid?0:q;
    if(!avoid)for(auto [a,b]:targets){
        int i=a*q+b;
        assert(!reducible[i]);
        ts+=lines[i];ts2+=lines[i]*lines[i];
        unique+=private_lines[i];least=min(least,private_lines[i]);
    }
    return {count,cols,lo,hi,total,square,(long long)targets.size(),ts,ts2,unique,least};
}
int main(int argc,char**argv){
    bool avoid=argc==2 && !strcmp(argv[1],"--avoid");
    assert(avoid || argc==1);
    init();
    vector<int> ids;
    vector<array<Poly,3>> bases;
    vector<vector<pair<int,int>>> points(q+1);
    int t;
    while(scanf("%d",&t)==1){
        array<Poly,3> basis;
        for(auto& p:basis)for(int& x:p)if(scanf("%d",&x)!=1 || x<0 || x>=q)return 1;
        int k;
        if(t<0 || t>q || scanf("%d",&k)!=1 || k<0 || k>N)return 1;
        for(int j=0;j<k;++j){
            int a,b;
            if(scanf("%d%d",&a,&b)!=2 || a<0 || b<0 || a>=q || b>=q)return 1;
            points[t].emplace_back(a,b);
        }
        bases.push_back(basis);ids.push_back(t);
    }

    vector<Stats> rows(ids.size());
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(int)ids.size();++i)rows[i]=run(avoid,ids[i],bases[i],points[ids[i]]);
    for(int i=0;i<(int)ids.size();++i){
        printf("%d",ids[i]);for(auto v:rows[i])printf(" %lld",v);puts("");
    }
}
