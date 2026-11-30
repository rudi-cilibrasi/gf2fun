// Enumerate the finite F_(1024^2) sources of q=1024 degree-halving sublines.
// Build with c++ -O3 -std=c++17 SOURCE -lntl -o prescribed-places.
#define HEIGHT_TWO_PLACE_HALVES_LIBRARY
#include "check_1229_height_two_place_halves.cpp"

namespace {
constexpr long q = 1024, period = q*q-1;
constexpr int small_modulus = (1<<20) + 9;  // X^20+X^3+1

void check(bool value, const char* message) {
    if (!value) throw std::logic_error(message);
}

struct Constants {
    std::vector<int> powers, logs;
    std::vector<GF2E> basis;
    LinearImage restriction;

    Constants(const PlaceHalving& model, int theta) : powers(2*period), logs(period+1,-1),
                                                       restriction(GF2E::degree()) {
        int x = 1;
        for (int i=0; i<period; ++i) {
            check(logs[x] == -1, "invalid degree-twenty generator");
            powers[i] = powers[i+period] = x;
            logs[x] = i;
            x <<= 1;
            if (x > period) x ^= small_modulus;
        }
        check(x == 1, "constant field powers do not close");

        GF2EX modulus;
        for (int j : {0, 3, 20}) SetCoeff(modulus, j);
        GF2E root, best;
        FindRoot(root, modulus);
        int matches = 0;
        for (int i=0; i<20; ++i, root=sqr(root)) {
            GF2E base;
            for (int j=19; j>=0; --j) base = base*root + ((theta >> j) & 1);
            auto it = model.encodings.find(as_integer(rep(base)));
            if (it == model.encodings.end() || it->second != 2) continue;
            if (!matches || as_integer(rep(root)) < as_integer(rep(best))) best = root;
            ++matches;
        }
        check(matches == 2, "incompatible quadratic constants");
        GF2E elt(1);
        for (int j=0; j<20; ++j, elt*=best) {
            basis.push_back(elt);
            check(restriction.insert(rep(elt), GF2X(j,1)), "dependent constant basis");
        }
    }

    GF2E embed(int mask) const {
        GF2E value;
        for (int j=0; mask; mask>>=1, ++j) if (mask & 1) value += basis[j];
        return value;
    }

    int restrict(const GF2E& value) const {
        GF2E mask;
        check(restriction.solve(rep(value), mask), "coefficient outside the quadratic constants");
        return conv<long>(as_integer(rep(mask)));
    }

    // Index nonzero arguments by powers of the constant generator and append zero.
    std::vector<int> evaluate(const GF2EX& polynomial) const {
        std::vector<int> out(period+1);
        for (long j=0; j<=deg(polynomial); ++j) {
            int digit = restrict(coeff(polynomial,j));
            if (!digit) continue;
            int exponent = logs[digit];
            for (long i=0; i<period; ++i) {
                out[i] ^= powers[exponent];
                exponent += j;
                if (exponent >= period) exponent -= period;
            }
        }
        out[period] = restrict(ConstTerm(polynomial));
        return out;
    }
};

GF2EX norm_polynomial(const GF2E& z, const GF2E& conjugate, long r) {
    const GF2E inverse_trace = inv(z+conjugate);
    GF2EX product;
    SetCoeff(product, 0, z*conjugate*inverse_trace);
    SetCoeff(product, 1, 1);
    SetCoeff(product, 2, inverse_trace);
    // Coefficient norm from F_(q^r) to F_(q^2), by doubling the orbit block.
    for (long block=1; block<r/2; block*=2) {
        GF2EX next;
        for (long j=0; j<=deg(product); ++j)
            SetCoeff(next, j, frobenius(coeff(product,j), 20*block));
        product *= next;
    }
    check(deg(product) == r, "incorrect coefficient norm degree");
    return product;
}

GF2E relative_trace(GF2E value, long r) {
    for (long block=1; block<r; block*=2) value += frobenius(value, 10*block);
    return value;
}

// The q-adic digits of inverse_exponent are (q/r)*(j+1) at j=0,...,r-2.
// Double both the plain product and the product with weights 1,2,...,block.
GF2E inverse_power(const GF2E& k, long r) {
    GF2E plain=k, weighted=k;
    for (long block=1; block<r; block*=2) {
        const GF2E shifted = frobenius(plain,10*block);
        weighted *= frobenius(weighted,10*block) * power(shifted,block);
        plain *= shifted;
    }
    // The extra last digit r contributes k^(q^r)=k after the q/r power.
    return power(weighted,q/r)/k;
}

// Given Tr(delta)=0 and a normalized trace-one element, solve B^q+B=delta.
GF2E additive_solution(const GF2E& delta, const GF2E& trace_one, long r) {
    GF2E coefficient = trace_one, summand = delta, prefix, result;
    for (long i=0; i<r; ++i) {
        result += coefficient*prefix;
        prefix += summand;
        coefficient = frobenius(coefficient,10);
        summand = frobenius(summand,10);
    }
    check(IsZero(prefix) && frobenius(result,10)+result == delta, "wrong additive solution");
    return result;
}

void scan(int degree, const ZZ& absolute, const ZZ& packed, int theta, bool binary_power) {
    check(degree == 4 || degree == 256 || degree == 1024, "unsupported parent degree");
    const long r = degree/2, m = 10*r;
    const GF2X f = from_integer(absolute);
    check(deg(f) == 2*m && packed >> (10*degree) == 1 && IterIrredTest(f), "invalid parent");
    GF2E::init(f);
    std::vector<long> shifts{2*m-10, m};
    for (long block=1; block<r; block*=2) shifts.push_back(10*block);
    FrobeniusMaps maps(shifts);
    batch_frobenius = &maps;
    const PlaceHalving model(packed,degree);
    const Constants constants(model,theta);
    const GF2E alpha = to_GF2E(GF2X(1,1));
    const QuadraticTarget target(alpha,m,model.numerator,model.denominator);
    const GF2E beta = eval(model.numerator,alpha)/eval(model.denominator,alpha);
    const GF2E gamma = frobenius(alpha,2*m-10);
    const GF2E beta_bar = frobenius(beta,m), gamma_bar = frobenius(gamma,m);
    check(beta != beta_bar && gamma != gamma_bar && frobenius(gamma,10) == alpha,
          "degenerate quadratic traces");
    const auto beta_norm = constants.evaluate(norm_polynomial(beta,beta_bar,r));
    const auto gamma_norm = constants.evaluate(norm_polynomial(gamma,gamma_bar,r));
    const ZZ subgroup = (power2_ZZ(m)-1)/(q-1);
    const ZZ inverse_exponent = InvMod(to_ZZ(q-1),subgroup);
    ZZ digits;
    for (long j=r-2; j>=0; --j) digits = q*digits+j+1;
    check((q/r)*digits == inverse_exponent, "incorrect q-adic expansion of inverse exponent");

    long norm_count = 0, trace_count = 0;
    GF2E trace_one;
    auto direct = [&](const GF2E& w, const GF2E& v, const GF2E& w_bar, const GF2E& v_bar,
                      const GF2E& pole, bool infinity) {
        const GF2E k = (w+w_bar)/(v+v_bar);
        const GF2E a = inverse_power(k,r);
        if (binary_power || norm_count == 0 || infinity)
            check(a == power(k,inverse_exponent), "literal exponentiation mismatch");
        const GF2E aq = frobenius(a,10);
        if (aq != a*k) return -1;  // The multiplicative norm is not one.
        const GF2E delta = a*w + aq*v;
        check(delta == a*w_bar + aq*v_bar, "additive target outside half field");
        if (!IsZero(relative_trace(delta,r))) return 0;
        if (IsZero(trace_one)) {
            // The quadratic traces of 1,alpha,... span the half field.
            GF2E x(1), xb(1);
            for (long j=0; j<2*m && IsZero(trace_one); ++j, x*=alpha, xb*=target.conjugate) {
                const GF2E tr = relative_trace(x+xb,r);
                if (!IsZero(tr)) trace_one = (x+xb)/tr;
            }
            check(!IsZero(trace_one) && IsOne(relative_trace(trace_one,r)), "no trace-one element");
        }
        const GF2E b = additive_solution(delta,trace_one,r);
        Matrix matrix = infinity ? Matrix{a,b,GF2E(0),GF2E(1)}
                                 : Matrix{b,a+b*pole,GF2E(1),pole};
        GF2EX residual;
        check(target.split_residual(matrix,residual) && deg(residual) <= 1,
              "prescribed source fails compact division");
        return 1;
    };
    for (long j=0; j<=period; ++j) {
        const int x = gamma_norm[j], y = beta_norm[j];
        check(x && y, "zero norm at a constant pole");
        const bool norm_one = (constants.logs[x]-constants.logs[y]) % (q-1) == 0;
        // Also check a fixed sample of rejected poles directly.
        if (!norm_one && j%65537 != 0 && j != period) continue;
        const int mask = j == period ? 0 : constants.powers[j];
        const GF2E t = constants.embed(mask);
        const int result = direct(inv(beta+t),frobenius(inv(gamma+t),10),
                                  inv(beta_bar+t),frobenius(inv(gamma_bar+t),10),t,false);
        check((result >= 0) == norm_one, "direct exponent differs from coefficient norm");
        if (!norm_one) continue;
        ++norm_count;
        trace_count += result;
        std::cout << "pole " << mask << ' ' << result << '\n';
    }
    const int infinity = direct(beta,alpha,beta_bar,target.conjugate,GF2E(0),true);
    std::cout << "total " << degree << ' ' << norm_count << ' ' << trace_count << ' ' << infinity << '\n';
    batch_frobenius = nullptr;
}
}

int main(int argc, char** argv) {
    try {
        const bool binary_power = argc == 2 && std::string(argv[1]) == "--binary-power";
        check(argc == 1 || binary_power, "optional argument: --binary-power");
        int degree, theta;
        ZZ absolute, packed;
        if (!(std::cin >> degree >> absolute >> packed >> theta) || theta < 1 || theta > period)
            throw std::invalid_argument("expected parent degree, absolute mask, relative mask and base embedding");
        std::string extra;
        check(!(std::cin >> extra), "unexpected input after parent");
        scan(degree,absolute,packed,theta,binary_power);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
