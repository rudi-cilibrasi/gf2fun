// Test the geometric splitting criterion on every child of a binary pencil.
// Build with -O3 -std=c++17 -lntl -lgmp.
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"

static void require(bool ok, const char* msg) {
    if (!ok) throw std::logic_error(msg);
}

static void test(const GF2E& x, long m) {
    // x has binary degree 2m by the calling certificate.
    const GF2E y = frobenius(x,m);
    const GF2E u = sqr(x), v = sqr(y);
    const GF2E b = (sqr(u)*x+u+1)/(x*(u+1));
    const GF2E c = (sqr(v)*y+v+1)/(y*(v+1));
    const GF2E z = frobenius(b,10);
    require(x != y && b != c && z != x && z != y, "degenerate source");
    // Coefficients of (H0+b*H1)/(T+x) plus lambda times its conjugate.
    const GF2E r = b+u, s = c+v;
    const GF2EX a4 = linear(GF2E(1), GF2E(1)), a3 = linear(y,x);
    const GF2EX a2 = linear(s,r), a1 = linear(1+y*s,1+x*r);
    const GF2EX a0 = linear(inv(y),inv(x));
    const GF2EX D = a4*sqr(a1)+a2*a1*a3+a0*sqr(a3);
    const GF2EX H = sqr(a2)+a1*a3;
    require(deg(D) == 3 && IsOne(GCD(D,diff(D))) && IsOne(GCD(D,H)),
            "critical value test");
}

int main() try {
    ZZ mask;
    long j;
    while (std::cin >> mask) {
        require(bool(std::cin >> j) && j >= 0 && j <= 65535, "pencil index");
        const GF2X p = from_integer(mask);
        const long n = deg(p);
        if ((n == 240 || n == 400) && j == 0) {
            require(IterIrredTest(p), "single input");
            GF2E::init(p);
            test(to_GF2E(GF2X(1,1)),n/2);
            std::cout << mask << " 1\n";
            continue;
        }
        require(j >= 1 && n >= 480 && n%40 == 0 && IterIrredTest(p), "parent degree");
        GF2E::init(p);
        QuadraticTarget t(n);
        Matrix M;
        require(find_pencil(t,j-1,1,true,M) == j, "pencil");
        GF2EX E;
        require(t.split_residual(M,E) && deg(E) == 4, "residual");
        const auto& [a,b,c,d] = M;
        require(!IsZero(c), "infinite child");
        test(d/c,n/4);
        GF2E w = scalar_generator(n), s(0);
        for (long k=0; k<1024; ++k) {
            require(!IsZero(a+s*c), "infinite child");
            test((b+s*d)/(a+s*c),n/4);
            if (!k) s=1;
            else s*=w;
        }
        require(IsOne(s), "scalar cycle");
        auto roots = FindRoots(E);
        require(roots.length()==4, "root count");
        for (const auto& x: roots) test(x,n/4);
        std::cout << mask << " 1029\n";
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
