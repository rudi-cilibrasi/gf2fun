// Verify each candidate r^a(1+r)^b = 1 in the source polynomial's own field.
#include <NTL/GF2X.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace NTL;

bool relation(const GF2XModulus& field, long a, long b) {
    const GF2X x=GF2X(1,1), y=x+1;
    const auto lhs=PowerXMod(a,field), rhs=PowerMod(y,std::abs(b),field);
    return b<0 ? lhs==rhs : IsOne(MulMod(lhs,rhs,field));
}

struct Candidate { long row,u,v,w,a,b; };

int main() {
    GF2X x(1,1);
    if (!relation(GF2XModulus(x*x+x+1),1,1) || !relation(GF2XModulus(x*x*x+x+1),3,-1)
        || relation(GF2XModulus(x*x*x+x+1),2,-1))
        throw std::runtime_error("planted positive or negative relation failed");
    std::array<long,6> row{};
    size_t total=0,hits=0;
    while (true) {
        std::vector<Candidate> batch;
        while (batch.size()<32768 && std::cin>>row[0]>>row[1]>>row[2]>>row[3]>>row[4]>>row[5])
            batch.push_back({row[0],row[1],row[2],row[3],row[4],row[5]});
        if (!std::cin && !std::cin.eof()) throw std::runtime_error("unreadable candidate stream");
        if (batch.empty()) break;
        #pragma omp parallel for schedule(dynamic,64) reduction(+:hits)
        for (size_t i=0;i<batch.size();++i) {
            const auto& c=batch[i];
            if (!(0<c.u && c.u<c.v && c.v<c.w && c.w<1229 && c.a>0))
                throw std::runtime_error("invalid sparse support or exponent");
            GF2X f(1229,1);
            for (auto j : {0L,c.u,c.v,c.w}) SetCoeff(f,j);
            if (relation(GF2XModulus(f),c.a,c.b)) {
                ++hits;
                #pragma omp critical
                std::cout << "relation " << c.row << ' ' << c.a << ' ' << c.b << '\n';
            }
        }
        total+=batch.size();
    }
    std::cout << "checked " << total << " relations " << hits << '\n';
}
