// Allow one duplicate in the eleven multipliers of the degree-1229 return test.
#include "check_1229_multiplier.hpp"
struct Search {
    int qs;
    vector<int> v;
    array<int,11> t{};
    vector<word> roots;
    Stats st;
    explicit Search(int q):qs(q){
        for(int j=1;j<=462510;j++){
            int p=1+58*q*j;
            if((p%8==1||p%8==7)&&gcd(p,15)==1)v.push_back(j);
        }
    }
    void test(word product,int d){
        st.lists++;
        // C divided by the eleven factors is 1 + 2458 R_1 r t_* .
        word low=product*minimum_t[d];
        if(low>limit)return;
        // If t_i cover the nonzero residues modulo 7, one factor is composite.
        unsigned mask=0;
        for(int x:t) mask|=1u<<(x%7);
        if((mask&126)==126)return;
        st.polys++;
        find_roots(t,c,roots);
        st.roots+=roots.size();
        if(roots.empty())return;
        // Bernoulli bound on (q/U)^11, rounding the product budget up.
        word cap=U+min<wide>(2*U,wide(U)*(limit+1-low)/(11*low));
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
};
struct Job {
    size_t next;
    int k, d, repeat;
    array<int,11> prefix;
    word product;
};
// Enumerate ten distinct multipliers, using the one at index r twice.
void walk(Search &s,size_t i,int k,word product,int d,int r,vector<Job>* jobs) {
    if(k==10){
        s.t[10]=s.t[r];
        s.test(product,d);
        return;
    }
    if(jobs && k==7){
        jobs->push_back({i,k,d,r,s.t,product});
        return;
    }
    for(;i+10-k<=s.v.size();++i){
        word a=product;
        for(int j=k;j<10;j++){
            int v=s.v[i+j-k];
            if(a>limit/v)return;
            a*=v;
            if(j==r){
                if(a>limit/v)return;
                a*=v;
            }
        }
        int x=s.t[k]=s.v[i];
        int f=(1+58*s.qs*x)%120;
        word b=product*x;
        if(k==r){b*=x;f=f*f%120;}
        walk(s,i+1,k+1,b,d*f%120,r,jobs);
    }
}
int main(int argc,char **argv){
    if(root_mode(argc,argv,462510))return 0;
    prepare();
    for(int qs:{41,59,43,11,29,53,23,13}){
        Search original(qs);
        Stats total;
        for(int r=9;r>=0;r--){
            vector<Job> jobs;
            walk(original,0,0,1,1,r,&jobs);
            Stats part;
            #pragma omp parallel
            {
                Search s=original;
                #pragma omp for schedule(dynamic,1)
                for(size_t w=0;w<jobs.size();w++){
                    auto &j=jobs[w];
                    s.t=j.prefix;
                    walk(s,j.next,j.k,j.product,j.d,j.repeat,nullptr);
                }
                #pragma omp critical
                part.join(s.st);
            }
            printf("%d ",r);part.print(qs);
            total.join(part);check(!part.hits);
        }
        printf("all "); total.print(qs);
    }
}
