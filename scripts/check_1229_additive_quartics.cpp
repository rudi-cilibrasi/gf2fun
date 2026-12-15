// Build with g++ -O3 -std=c++17 check_1229_additive_quartics.cpp -lntl -lgmp.
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"
#include <set>

namespace {
using Coeff = std::array<GF2E,4>;
const int exponents[] = {0, 1, 2, 4};

void require(bool ok, const char* message) {
    if (!ok) throw std::logic_error(message);
}

GF2EX compact(const Coeff& c) {
    GF2EX x;
    SetX(x);
    auto h = power(x,5)+sqr(x)+1, l = power(x,3)+x;
    GF2EX a;
    for (int i = 0; i < 4; ++i) {
        int j = exponents[i];
        a += c[i]*power(h,j)*power(l,4-j)+frobenius(c[i],10)*power(x,j)*power(l,4);
    }
    return a;
}

GF2EX norm_product(const GF2EX& f, int length) {
    if (length == 1) return f;
    int m = length/2;
    GF2EX a = norm_product(f,m), b;
    for (long i = 0; i <= deg(a); ++i)
        SetCoeff(b,i,frobenius(coeff(a,i),m));
    a *= b;
    if (length%2) {
        clear(b);
        for (long i = 0; i <= deg(f); ++i)
            SetCoeff(b,i,frobenius(coeff(f,i),2*m));
        a *= b;
    }
    return a;
}

GF2X read_binary(int limit) {
    ZZ z;
    require(bool(std::cin >> z) && z >= 0 && NumBits(z) <= limit, "invalid mask");
    return from_integer(z);
}

// Write the coefficients in the power basis of a trace-one element w of K.
// The polynomial for w evaluated at X^2+X then defines the quadratic extension.
GF2X lift(const Coeff& c, GF2E w, std::array<GF2X,4>& coordinates) {
    GF2X f = MinPolyMod(rep(w),GF2E::modulus(),380);
    require(deg(f) == 380, "subfield generator");
    GF2E base = w;
    for (int i = 0; !IsOne(trace(w)); ++i) {
        require(i < 380, "trace-one search");
        w *= base;
    }
    f = MinPolyMod(rep(w),GF2E::modulus(),380);
    require(deg(f) == 380, "short trace-one element");
    LinearImage map(1140);
    GF2E v(1);
    for (int i = 0; i < 380; ++i, v *= w)
        require(map.insert(rep(v),GF2X(i,1)), "dependent power basis");
    for (int i = 0; i < 4; ++i) {
        GF2E u;
        require(map.solve(rep(c[i]),u), "coefficient outside subfield");
        coordinates[i] = rep(u);
    }
    GF2X result, x = GF2X(2,1)+GF2X(1,1);
    for (int i = 380; i >= 0; --i) result = result*x+coeff(f,i);
    require(deg(result) == 760 && IterIrredTest(result), "quadratic extension");
    return result;
}

std::set<ZZ> sources(const GF2X& field, const std::array<GF2X,4>& coordinates) {
    GF2E::init(field);
    Coeff c;
    for (int i = 0; i < 4; ++i)
        c[i] = to_GF2E(CompMod(coordinates[i],GF2X(2,1)+GF2X(1,1),GF2E::modulus()));
    LinearImage map(760);
    std::vector<GF2E> roots;
    for (int i = 0; i < 760; ++i) {
        GF2X bit(i,1);
        GF2E x = to_GF2E(bit);
        auto y = c[1]*x+c[2]*sqr(x)+c[3]*sqr(sqr(x));
        GF2X image = rep(y+frobenius(y,10));
        GF2E solution;
        if (map.solve(image,solution)) roots.push_back(x+solution);
        else map.insert(image,bit);
    }
    GF2E origin;
    require(roots.size() == 12 && map.solve(rep(c[0]+frobenius(c[0],10)),origin),
            "source dimension");
    std::set<ZZ> masks;
    for (int i = 0; i < 4096; ++i) {
        GF2E x = origin;
        for (int j = 0; j < 12; ++j) if ((i>>j)&1) x += roots[j];
        auto y = c[0]+c[1]*x+c[2]*sqr(x)+c[3]*sqr(sqr(x));
        require(y == frobenius(y,10), "invalid source");
        GF2X f = MinPolyMod(rep(x),GF2E::modulus());
        require(deg(f) == 380 || deg(f) == 760, "short source");
        masks.insert(as_integer(f));
    }
    long sum = 0;
    for (const ZZ& m : masks) sum += NumBits(m)-1;
    require(sum == 4096*380, "source multiplicities");
    return masks;
}
}

int main() {
    GF2X model = read_binary(1230), parent = read_binary(1141);
    require(deg(parent) == 1140 && IterIrredTest(parent), "parent");
    GF2E::init(parent);
    Coeff c;
    for (auto& a : c) a = to_GF2E(read_binary(1140));
    require(!IsZero(c[1]) && !IsZero(c[3]), "source degree");
    GF2E t = to_GF2E(GF2X(1,1)), t1 = frobenius(t,380), t2 = frobenius(t1,380);
    GF2EX x, residual;
    SetX(x);
    GF2EX cubic = (x+t)*(x+t1)*(x+t2);
    require(divide(residual,compact(c),cubic) && deg(residual) == 17, "compact division");
    GF2EX norm = norm_product(residual,380);
    GF2X e;
    for (int i = 0; i <= deg(norm); ++i) {
        require(deg(rep(coeff(norm,i))) <= 0, "nonbinary norm");
        if (IsOne(coeff(norm,i))) SetCoeff(e,i);
    }
    require(deg(e) == 6460 && IsOne(GCD(e,diff(e))), "residual norm");
    auto factors = SFCanZass(e);
    std::array<GF2X,4> coordinates;
    GF2X field = lift(c,t+t1+t2,coordinates);
    auto masks = sources(field,coordinates);
    GF2XModulus m(model);
    GF2X source(0,1);
    for (const auto& mask : masks) MulMod(source,source,from_integer(mask),m);
    GF2X lhs = MulMod(parent,e%model,m);
    for (int i = 0; i < 10; ++i) SqrMod(lhs,lhs,m);
    auto h = GF2X(3,1)+GF2X(1,1);
    require(lhs == MulMod(source,PowerMod(h,4*380*1024,m),m), "field identity");
    for (const auto& mask : masks) std::cout << "S " << mask << '\n';
    for (const auto& f : factors) std::cout << "E " << as_integer(f) << '\n';
}
