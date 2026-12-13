// Count distinct degree-six pencil relations by their first prescribed root.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int q=1024,N=q*q;
static int lg[q], ex[2*q], inv[q];
static unsigned short times_table[q][q];
static int mul(int x,int y){return times_table[x][y];}
struct Quad { int y,z,yz,z2y,z3,y4,z5,y5; };
static vector<Quad> quads;
static void init(){
    int x=1;
    for(int i=0;i<q-1;i++){
        ex[i]=ex[i+q-1]=x;lg[x]=i;
        x*=2;if(x>=q)x^=0x409;
    }
    for(int i=1;i<q;i++){
        assert(ex[lg[i]]==i);
        inv[i]=ex[q-1-lg[i]];
        for(int j=1;j<q;j++)times_table[i][j]=ex[lg[i]+lg[j]];
    }
    for(int z=1;z<q;z++){
        bool split[q]={};
        for(int i=0;i<q;i++)split[mul(i,i^z)]=true;
        for(int y=0;y<q;y++)if(!split[y]){
            int z2=mul(z,z),z3=mul(z2,z),y4=mul(y,z2^y);
            quads.push_back({y,z,mul(y,z),z2^y,z3,y4,mul(z3,z)^y4,mul(z3,y)});
        }
    }
    assert(quads.size()==(N-q)/2);
}
using Poly=array<int,6>;
struct Data {int anchor,plane; array<Poly,3> p;};
static int eval(const Poly& p,int x){
    int a=p[5];for(int i=4;i>=0;i--)a=mul(x,a)^p[i];return a;
}
static pair<int,int> rem(const Poly& p,const Quad& u){
    auto t2=times_table[p[2]],t3=times_table[p[3]],t4=times_table[p[4]],t5=times_table[p[5]];
    return {p[0]^t2[u.y]^t3[u.yz]^t4[u.y4]^t5[u.y5],
            p[1]^t2[u.z]^t3[u.z2y]^t4[u.z3]^t5[u.z5]};
}
// One byte per line. A rational root is required, earlier anchors are forbidden.
static int count_lines(const Data& d, int audit){
    vector<unsigned char> state(N);
    auto& p=d.p;
    for(int x=q-1;x>=0;x--){
        int a=eval(p[0],x),b=eval(p[1],x),c=eval(p[2],x);
        unsigned char mark=x<d.anchor?0:1;
        if(b){
            int slope=mul(a,inv[b]),offset=mul(c,inv[b]);
            for(int m=0;m<q;m++)state[m*q+(mul(m,slope)^offset)]=mark;
        }else if(a){
            fill_n(&state[mul(c,inv[a])*q],q,mark);
        }else if(!c)fill(state.begin(),state.end(),mark);
    }
    state[0]=0;
    int count=0;
    for(const auto& u:quads){
        auto [a,b]=rem(p[0],u);
        auto [c,d1]=rem(p[1],u);
        int det=mul(a,d1)^mul(b,c);
        if(!det)continue;
        auto [e,f]=rem(p[2],u);
        int m=mul(inv[det],mul(d1,e)^mul(c,f));
        int n=mul(inv[det],mul(b,e)^mul(a,f));
        int i=m*q+n;
        if(!state[i])continue;
        if(audit && count%1024==0){
            Poly E;
            for(int j=0;j<6;j++)E[j]=mul(m,p[0][j])^mul(n,p[1][j])^p[2][j];
            int root=0;
            while(root<q && eval(E,root))root++;
            assert(root>=d.anchor && root<q);
            for(int j=5;j>=2;j--){
                E[j-1]^=mul(u.z,E[j]);E[j-2]^=mul(u.y,E[j]);
            }
            assert(!E[0] && !E[1]);
        }
        ++count;state[i]=0;
    }
    return count;
}
int main(){
    init();vector<Data> input;
    Data d;
    while(scanf("%d%d",&d.anchor,&d.plane)==2){
        for(auto& p:d.p)for(int& x:p)if(scanf("%d",&x)!=1||x<0||x>=q)return 1;
        input.push_back(d);
    }
    vector<int> out(input.size());
    #pragma omp parallel for schedule(dynamic,2)
    for(int i=0;i<(int)input.size();++i)out[i]=count_lines(input[i],i%157==0);
    for(int i=0;i<(int)out.size();++i)printf("%d %d %d\n",input[i].anchor,input[i].plane,out[i]);
}
