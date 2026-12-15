// Certify that all finite roots in a third-level pencil have binary degree 140.
// With --cubics, certify binary degree 60 for a binary degree-120 parent.
// With --fourteen, certify binary degree 280 for a binary degree-560 parent.
// With --nineteen, certify binary degree 380 for a binary degree-760 parent.
// Build with g++ -O3 -std=c++17 check_1229_product_lines.cpp -lntl -lgmp
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"

static GF2EX twist(const GF2EX& f, long k) {
    GF2EX t;
    for (long i = 0; i <= deg(f); ++i) SetCoeff(t, i, frobenius(coeff(f, i), k));
    return t;
}

static void check_source(const Matrix& matrix, const std::array<long,3>& tests) {
    const auto& [a,b,c,d] = matrix;
    const GF2EX left = linear(a,b), right = linear(c,d);
    const GF2EX u = frobenius(a,10)*right + frobenius(c,10)*left;
    const GF2EX v = frobenius(b,10)*right + frobenius(d,10)*left;
    if (deg(u) != 1) throw std::logic_error("source contains infinity");
    for (long k : tests) {
        GF2EX h = u*twist(v,k) + v*twist(u,k);
        if (IsZero(h)) throw std::logic_error("zero eliminant");
        if (deg(h) == 0) continue;
        MakeMonic(h);
        GF2EX x;
        SetX(x);
        GF2EXModulus mod(h);
        x %= h;
        for (int j = 0; j < 10; ++j) SqrMod(x,x,mod);
        if (!IsOne(GCD(h,x*u+v))) throw std::logic_error("possible short source");
    }
}

static void check_line(const ZZ& mask, long j, const std::array<long,3>& tests) {
    const long degree = 4*tests.back();
    GF2X parent = from_integer(mask);
    if (deg(parent) != degree || !IterIrredTest(parent) || j < 1 || j > 65535)
        throw std::invalid_argument("invalid binary input");
    GF2E::init(parent);
    QuadraticTarget target(degree);
    Matrix matrix;
    if (find_pencil(target,j-1,1,true,matrix) != j) throw std::logic_error("bad line");
    check_source(matrix, tests);
    GF2EX f;
    if (!target.split_residual(matrix,f) || deg(f) != 4)
        throw std::logic_error("expected four residual roots");
    GF2EXModulus mod(f);
    GF2EX x,y;
    SetX(x);
    y = x;
    for (int i = 1; i <= tests.back(); ++i) {
        SqrMod(y,y,mod);
        const bool test = std::find(tests.begin(),tests.end(),i) != tests.end();
        if (test && !IsOne(GCD(y+x,f)))
            throw std::logic_error("short residual");
    }
}

int main(int argc, char** argv) try {
    std::array<long,3> tests{20,28,70};
    if (argc == 2 && std::string(argv[1]) == "--cubics") tests = {12,20,30};
    else if (argc == 2 && std::string(argv[1]) == "--nineteen") tests = {20,76,190};
    else if (argc == 2 && std::string(argv[1]) == "--fourteen") tests = {40,56,140};
    else if (argc != 1) throw std::invalid_argument("expected no arguments, --cubics, --fourteen or --nineteen");
    ZZ mask;
    long count = 0, j;
    while (std::cin >> mask) {
        if (!(std::cin >> j)) throw std::invalid_argument("missing index");
        check_line(mask,j,tests);
        ++count;
    }
    std::cout << count << "\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
