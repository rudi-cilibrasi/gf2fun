// Exhaust the twelve-distinct-prime exception in the degree-1229 return test.
// Compile with g++ -O3 -std=c++17 -fopenmp. No external libraries required.
#include "check_1229_multiplier.hpp"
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
    if(root_mode(argc,argv,35577))return 0;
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
