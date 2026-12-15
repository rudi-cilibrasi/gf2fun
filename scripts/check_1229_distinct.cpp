// Exhaust the twelve-distinct-prime exception in the degree-1229 return test.
// Compile with g++ -O3 -std=c++17 -fopenmp. No external libraries required.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using word = uint64_t;
using wide = __uint128_t;
constexpr word P = 36202654120499ULL, U = 914514523901146386ULL;
constexpr word c = 18706451992720ULL, limit = 7232383486409925ULL;
constexpr word radix = (wide(1)<<64) % P;
constexpr word negative_inverse() {
    word x=1;
    for(int i=0;i<6;i++) x*=2-P*x;
    return -x;
}
static_assert(negative_inverse()*P==word(-1));
void check(bool b) { if(!b) abort(); }
// Montgomery residues. Even a sum of 32 products is below P * 2^64.
inline word reduce(wide x) {
    word y=(x+wide(word(x)*negative_inverse())*P)>>64;
    return y>=P ? y-P : y;
}
inline word mul(word x,word y) {return reduce(wide(x)*y);}
inline word add(word x,word y) {return x+y>=P ? x+y-P : x+y;}
inline word sub(word x,word y) {return x<y ? x+P-y : x-y;}
word encode(word x) {return wide(x)*radix%P;}
word power(word a,word n) {
    word b=radix;
    for(;n;n>>=1,a=mul(a,a)) if(n&1) b=mul(a,b);
    return b;
}
struct Poly {
    word a[12]={};
    int d=-1;
    void trim() {while(d>=0&&!a[d])--d;}
    void monic() {
        check(d>=0);
        word u=power(a[d],P-2);
        for(int i=0;i<=d;i++) a[i]=mul(a[i],u);
        check(a[d]==radix);
    }
};
Poly remainder(Poly f,const Poly &g) {
    check(g.d>=0 && g.a[g.d]==radix);
    while(f.d>=g.d) {
        word t=f.a[f.d];
        for(int i=0;i<g.d;i++) f.a[f.d-g.d+i]=sub(f.a[f.d-g.d+i],mul(t,g.a[i]));
        f.a[f.d--]=0;
        f.trim();
    }
    return f;
}
Poly common(Poly f,Poly g) {
    while(g.d>=0){
        g.monic();
        Poly h=remainder(f,g);
        f=g;g=h;
    }
    return f;
}
// Return (x+b)^n mod f, f monic of degree d >= 2.
template<int fixed=0>
Poly pow_linear(const Poly &f,word b,word n) {
    int d=fixed?fixed:f.d;
    word neg[11],a[11]={b,radix};
    for(int j=0;j<d;j++)neg[j]=sub(0,f.a[j]);
    for(word bit=word(1)<<(62-__builtin_clzll(n));bit;bit>>=1) {
        wide h[21]={};
        for(int i=0;i<d;i++){
            h[i+i]+=wide(a[i])*a[i];
            for(int j=0;j<i;j++)h[i+j]+=wide(a[i]*2)*a[j];
        }
        for(int i=2*d-2;i>=d;i--){
            word u=reduce(h[i]);
            for(int j=0;j<d;j++)h[i-d+j]+=wide(u)*neg[j];
        }
        for(int j=0;j<d;j++)a[j]=reduce(h[j]);
        if(n&bit) {
            word u=a[d-1];
            for(int j=d-1;j>=0;j--)
                a[j]=add(j?a[j-1]:0,reduce(wide(u)*neg[j]+wide(b)*a[j]));
        }
    }
    Poly r;
    copy(a,a+d,r.a);
    r.d=d-1;r.trim();
    return r;
}
void split(const Poly &f,vector<word> &roots) {
    if(f.d==0)return;
    if(f.d==1){roots.push_back(reduce(sub(0,f.a[0])));return;}
    for(word j=0;j<P;j++){
        Poly g=pow_linear(f,encode(j),(P-1)/2);
        g.a[0]=sub(g.a[0],radix);g.d=max(g.d,0);g.trim();
        Poly h=common(f,g);
        if(!h.d || h.d==f.d)continue;
        Poly rest=f,other;
        other.d=f.d-h.d;
        for(int i=other.d;i>=0;i--){
            word t=other.a[i]=rest.a[i+h.d];
            for(int k=0;k<=h.d;k++)rest.a[i+k]=sub(rest.a[i+k],mul(t,h.a[k]));
        }
        rest.trim();check(rest.d==-1);
        split(h,roots);split(other,roots);
        return;
    }
    abort();
}
void find_roots(const array<int,11> &t,word target,vector<word> &roots) {
    Poly f; f.d=0; f.a[0]=radix;
    for(int v:t){
        word b=encode(2458ULL*v);
        for(int i=++f.d;i>0;i--) f.a[i]=add(f.a[i],mul(b,f.a[i-1]));
    }
    f.a[0]=sub(f.a[0],encode(target)); f.monic();
    Poly g=pow_linear<11>(f,0,P);
    g.a[1]=sub(g.a[1],radix); g.d=max(1,g.d);g.trim();
    Poly h=common(f,g);
    roots.clear();split(h,roots);
    check(int(roots.size())==h.d);
    for(word q:roots) {
        word x=radix;
        for(int v:t)x=mul(x,encode(1+wide(q)*2458*v%P));
        check(reduce(x)==target);
    }
}
struct Stats {
    word lists=0,polys=0,roots=0,lifts=0,tests=0,hits=0;
    void join(const Stats &s){
        lists+=s.lists;polys+=s.polys;roots+=s.roots;
        lifts+=s.lifts;tests+=s.tests;hits+=s.hits;
    }
    void print(int q)const{
        printf("%d %lu %lu %lu %lu %lu %lu\n",q,lists,polys,roots,lifts,tests,hits);
        fflush(stdout);
    }
};
int minimum_t[120];
void prepare(){
    for(int d=0;d<120;d++){
        minimum_t[d]=121;
        for(int t=1;t<=120;t++) for(int r=1;r<60;r++)
            if(gcd(r,60)==1 && (d*(1+58*r*t)-7)%120==0)
                minimum_t[d]=min(minimum_t[d],t);
    }
}
bool divisor(word q,int t){
    wide p=1+wide(2458)*q*t;
    check(p<(wide(1)<<96));
    wide x=1<<13;
    for(int i=0;i<38;i++)x=(x<<32)%p;
    return x==1;
}
struct Search {
    int qs;
    vector<int> v;
    array<int,11> t{};
    vector<word> roots;
    Stats st;
    explicit Search(int q):qs(q){
        for(int j=1;j<=35577;j++){
            int p=1+58*q*j;
            if((p%8==1||p%8==7)&&gcd(p,15)==1)v.push_back(j);
        }
    }
    void test(word product,int d){
        st.lists++;
        // C divided by the eleven factors is 1 + 2458 R_1 r t_* .
        word low=product*minimum_t[d];
        if(low>limit)return;
        st.polys++;
        find_roots(t,c,roots);
        st.roots+=roots.size();
        if(roots.empty())return;
        // Bernoulli bound on (q/U)^11, rounding the product budget up.
        word cap=U+min<wide>(U,wide(U)*(limit+1-low)/(11*low));
        // For each small prime mark forbidden residues of q.
        constexpr int primes[]={7,11,13,17,19};
        unsigned masks[5]={};
        for(int k=0;k<5;k++){
            int l=primes[k];
            masks[k]=1;
            for(int j:t){
                int a=2458*j%l;
                for(int i=1;i<l;i++)if((1+a*i)%l==0)masks[k]|=1u<<i;
            }
        }
        for(word x:roots){
            word first=x+P*((x+60-qs)%60);
            constexpr word step=60*P;
            first+=step*((U-first)/step+1);
            check(first>U && first<=U+step && first%60==word(qs));
            for(word q=first;q<=cap;q+=step){
                st.lifts++;
                if((masks[0]>>(q%7)|masks[1]>>(q%11)|masks[2]>>(q%13)|
                    masks[3]>>(q%17)|masks[4]>>(q%19))&1)continue;
                st.tests++;
                if(divisor(q,t[0])){
                    st.hits++;
                    printf("candidate %lu %d\n",q,t[0]);fflush(stdout);
                }
            }
        }
    }
    void walk(size_t i,int k,word product,int d){
        for(;i+k<=v.size();++i){
            word a=product;
            for(int j=0;j<k;j++){
                if(a>limit/v[i+j])return;
                a*=v[i+j];
            }
            t[11-k]=v[i];
            int m=d*(1+58*qs*v[i]%120)%120;
            if(k==1)test(a,m);
            else walk(i+1,k-1,product*v[i],m);
        }
    }
};
struct Job {
    size_t next;
    array<int,11> prefix;
    word product;
    int d;
};
void partition_jobs(Search &s,vector<Job> &jobs,size_t i,int k,word product,int d){
    if(k==3){
        jobs.push_back({i,s.t,product,d});
        return;
    }
    for(;i+k<=s.v.size();++i){
        word a=product;
        for(int j=0;j<k;j++){
            if(a>limit/s.v[i+j])return;
            a*=s.v[i+j];
        }
        s.t[11-k]=s.v[i];
        int m=d*(1+58*s.qs*s.v[i]%120)%120;
        partition_jobs(s,jobs,i+1,k-1,product*s.v[i],m);
    }
}
int main(int argc,char **argv){
    if(argc==2 && string(argv[1])=="--roots"){
        word target;
        while(cin>>target){
            array<int,11> t;
            for(int &v:t)check(bool(cin>>v)&&v>0&&v<=35577);
            vector<word> roots;
            find_roots(t,target,roots);
            cout<<roots.size();
            for(word x:roots)cout<<' '<<x;
            cout<<'\n';
        }
        return 0;
    }
    check(argc==1);
    prepare();
    for(int qs:{41,59,43,11,29,53,23,13}){
        Search original(qs);
        Stats total;
        vector<Job> jobs;
        partition_jobs(original,jobs,0,11,1,1);
        #pragma omp parallel
        {
            Search s(qs);
            #pragma omp for schedule(dynamic,1)
            for(size_t w=0;w<jobs.size();w++){
                auto &j=jobs[w];
                s.t=j.prefix;
                s.walk(j.next,3,j.product,j.d);
            }
            #pragma omp critical
            total.join(s.st);
        }
        total.print(qs);check(!total.hits);
    }
}
