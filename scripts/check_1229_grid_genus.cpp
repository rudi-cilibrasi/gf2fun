// g++ -O3 -std=c++17 -fopenmp check_1229_grid_genus.cpp -o points
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Row = std::array<unsigned, 25>;
struct Field {
    int n;
    std::vector<int> log, power, reps;
    explicit Field(int m) : n((1<<m)-1), log(n+1,-1), power(2*n+1) {
        const int mod[] = {0,3,7,11,19,37,91,131,285,529,1135,2053,4331,8219,16553,32821,65581};
        int x=1;
        for (int i=0;i<n;++i) {
            if (!x || log[x]!=-1) throw std::logic_error("multiplicative period");
            log[x]=i;
            power[i]=power[i+n]=x;
            x<<=1;
            if (x>n) x^=mod[m];
        }
        if (x!=1) throw std::logic_error("generator does not return");
        for (int i=0;i<n;++i) {
            int j=2*i%n;
            while (j>i) j=2*j%n;
            if (j==i) reps.push_back(i);
        }
    }

    using Poly=std::array<int, 50>;
    int degree(const Poly &f) const {
        int k=49;
        while (k>=0 && !f[k]) --k;
        return k;
    }
    void reduce(Poly &f, const Poly &g) const {
        int b=degree(g);
        if (b<0) throw std::logic_error("zero divisor");
        for (int i=degree(f);i>=b;--i) if (f[i]) {
            int a=log[f[i]]-log[g[b]];
            if (a<0) a+=n;
            for (int j=0;j<b;++j)
                if (g[j]) f[i-b+j]^=power[a+log[g[j]]];
            f[i]=0;
        }
    }
    Poly gcd(Poly a, Poly b) const {
        while (degree(b)>=0) {
            reduce(a,b);
            a.swap(b);
        }
        return a;
    }
    int fibre(Poly f, const Poly &dx) const {
        if (degree(f)<0) throw std::logic_error("vertical component");
        if (degree(f)==0) return 0;
        Poly a{};
        a[1]=1;
        for (int b=n;b;b>>=1) {
            Poly s{};
            for (int i=0;i<25;++i)
                if (a[i]) s[2*i]=power[2*log[a[i]]];
            reduce(s,f);
            a=s;
        }
        a[1]^=1;
        Poly roots=gcd(a,f), dy{};
        for (int i=1;i<25;i+=2) dy[i]=f[i];
        if (!roots[0]) {
            for (int i=0;i<25;++i) roots[i]=roots[i+1];
        }
        return degree(roots)-degree(gcd(gcd(roots,dx),dy));
    }
    int points(const Row& row) const {
        int count=0;
        for (int i:reps) {
            int orbit=1;
            for (int j=2*i%n;j!=i;j=2*j%n) ++orbit;
            int xp[25]; Poly f{}, dx{};
            for (int j=0;j<25;++j) xp[j]=power[i*j%n];
            for (int j=0;j<25;++j) {
                for (unsigned v=row[j];v;v&=v-1) {
                    int bit=__builtin_ctz(v);
                    f[j]^=xp[bit];
                    if (bit&1) dx[j]^=xp[bit];
                }
            }
            if (n>=255) { count+=orbit*fibre(f,dx); continue; }
            // Evaluate F, X F_X and Y F_Y on the nonzero Y fibre.
            for (int j=0;j<n;++j) {
                int value=0, derivx=0, derivy=0, e=0;
                for (int k=0;k<25;++k) {
                    if (f[k]) {
                        int c=power[log[f[k]]+e];
                        value^=c;
                        if (k&1) derivy^=c;
                    }
                    if (dx[k]) derivx^=power[log[dx[k]]+e];
                    e+=j;
                    if (e>=n) e-=n;
                }
                if (!value && (derivx || derivy)) count+=orbit;
            }
        }
        return count;
    }
};

int main() {
    int top;
    if (!(std::cin>>top) || top<1 || top>16) return 1;
    std::vector<Field> fields;
    for (int m=1;m<=top;++m) fields.emplace_back(m);
    std::vector<Row> rows;
    int length;
    while (std::cin>>length) {
        if (length<1 || length>25) return 1;
        Row row{};
        for (int i=0;i<length;++i)
            if (!(std::cin>>row[i]) || row[i]>=(1u<<25)) return 1;
        rows.push_back(row);
    }
    if (!std::cin.eof()) return 1;
    std::vector<std::vector<int>> out(rows.size());
    #pragma omp parallel for schedule(dynamic)
    for (int i=0;i<int(rows.size());++i)
        for (const auto &field:fields) out[i].push_back(field.points(rows[i]));
    for (const auto &line:out) {
        for (int v:line) std::cout<<v<<' ';
        std::cout<<'\n';
    }
}
