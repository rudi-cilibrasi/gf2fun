// Optional fast Lucas trace over (Z/m)[sqrt(5)]. Read m,a,b and a positive
// hexadecimal E. Output the coordinates of V_E(a+b*sqrt(5)), with V_0=2.
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <utility>
#include <utility>

struct Pair { mpz_class a,b; };

mpz_class binary_product(const mpz_class& m, Pair z, unsigned long steps) {
    const Pair start=z;
    mpz_class result(1);
    if (z.b==0) {
        for (unsigned long i=0;i<steps;++i) {
            z.a=(z.a*z.a-2)%m;
            result=(result*(z.a-start.a))%m;
        }
    } else {
        for (unsigned long i=0;i<steps;++i) {
            mpz_class b=(2*z.a*z.b)%m;
            z.a=(z.a*z.a+5*z.b*z.b-2)%m;
            z.b=b;
            mpz_class da=z.a-start.a, db=z.b-start.b;
            result=(result*((da*da-5*db*db)%m))%m;
        }
    }
    return (result+m)%m;
}

int main(int argc,char** argv) {
    mpz_class m,e;
    Pair z;
    std::string hex;
    if (!(std::cin>>m>>z.a>>z.b) || m<=1) return 1;
    if (argc==2 && std::string(argv[1])=="binary") {
        unsigned long count;
        if (!(std::cin>>count) || count==0) return 1;
        std::cout<<binary_product(m,z,count)<<'\n';
        return 0;
    }
    if (argc!=1 || !(std::cin>>hex) || e.set_str(hex,16)!=0 || e<=0) return 1;
    auto twice=[&](const Pair& x) -> Pair {
        return {mpz_class((x.a*x.a+5*x.b*x.b-2)%m), mpz_class((2*x.a*x.b)%m)};
    };
    auto adjacent=[&](const Pair& x,const Pair& y) -> Pair {
        return {mpz_class((x.a*y.a+5*x.b*y.b-z.a)%m),mpz_class((x.a*y.b+x.b*y.a-z.b)%m)};
    };
    Pair a=z,b=twice(z);
    for (long i=long(mpz_sizeinbase(e.get_mpz_t(),2))-2;i>=0;--i) {
        Pair t=adjacent(a,b);
        if (mpz_tstbit(e.get_mpz_t(),i)) { b=twice(b); a=std::move(t); }
        else { a=twice(a); b=std::move(t); }
    }
    std::cout<<(a.a+m)%m<<' '<<(a.b+m)%m<<'\n';
}
