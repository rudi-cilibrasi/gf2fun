// Verify prescribed-pole halvings in the common constant field independently of the sieve.
#define main ordinary_dyadic_main
#include "degree_1229_dyadic.cpp"
#undef main
#include "seroussi_pencil_tangencies_1229.hpp"

// One job is a signed product in the original field with its claimed cofactor log.
void check_orders() {
    ZZ modulus, known, cofactor;
    std::array<ZZ, 4> primes;
    if (!(std::cin >> modulus >> known >> cofactor)) throw std::invalid_argument("missing group data");
    for (auto& p : primes) std::cin >> p;
    const GF2XModulus model(from_integer(modulus));
    const ZZ group = power2_ZZ(deg(model.f))-1;
    if (known*cofactor != group) throw std::invalid_argument("invalid order decomposition");
    const GF2X generator = PowerMod(GF2X(1,1), known, model);
    long size, row = 0;
    ZZ exponent;
    while (std::cin >> exponent >> size) {
        GF2X value(0,1);
        for (long i = 0; i < size; ++i) {
            ZZ mask, weight;
            if (!(std::cin >> mask >> weight)) throw std::invalid_argument("missing product factor");
            const GF2X term = PowerMod(from_integer(mask) % model.f, abs(weight), model);
            MulMod(value, value, weight < 0 ? InvMod(term, model.f) : term, model);
        }
        if (exponent < 0 || exponent >= cofactor ||
            PowerMod(value, known, model) != PowerMod(generator, exponent, model))
            throw std::logic_error("wrong numerical logarithm");
        ZZ index = GCD(exponent, cofactor);
        for (const auto& p : primes)
            if (IsOne(PowerMod(value, group/p, model))) index *= p;
        std::cout << row++ << ' ' << index << '\n';
    }
    if (!std::cin.eof()) throw std::invalid_argument("invalid numerical product");
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "--tangencies") return seroussi_tangencies::check();
        if (argc == 2 && std::string(argv[1]) == "--orders") {
            check_orders();
            return 0;
        }
        if (argc != 1) throw std::invalid_argument("expected no arguments, --orders or --tangencies");
        ZZ modulus, constants;
        if (!(std::cin >> modulus >> constants)) throw std::invalid_argument("missing moduli");
        GF2X field = from_integer(modulus), extension = from_integer(constants);
        if (deg(field) != 1229 || deg(extension) != 100 ||
            !IterIrredTest(field) || !IterIrredTest(extension))
            throw std::invalid_argument("invalid field modulus");
        GF2XModulus model(field), fixed(extension);
        GF2E::init(extension);
        const ZZ norm_exponent = (power2_ZZ(50) - 1)/1023;
        const ZZ root_exponent = InvMod(to_ZZ(1023), norm_exponent);
        ZZ p, alpha_bits, pole_mask, pole_bits;
        long row = 0;
        while (std::cin >> p >> alpha_bits >> pole_mask >> pole_bits) {
            QuadraticTarget target(100);
            const GF2E alpha = to_GF2E(from_integer(alpha_bits)), u = to_GF2E(from_integer(pole_bits));
            if (as_integer(MinPolyMod(rep(alpha), fixed)) != p || NumBits(p) != 101 ||
                as_integer(MinPolyMod(rep(u), fixed)) != pole_mask || frobenius(u, 50) != u)
                throw std::logic_error("incorrect target or pole");
            target.alpha = alpha;
            target.conjugate = frobenius(alpha, 50);
            GF2EX x;
            SetX(x);
            target.quadratic = (x+alpha)*(x+target.conjugate);
            const GF2E beta = eval(target.h0, alpha)/eval(target.h1, alpha);
            const GF2E gamma = frobenius(alpha, 90);
            const GF2E w = inv(beta+u), v = frobenius(inv(gamma+u), 10);
            const GF2E k = (w+frobenius(w, 50))/(v+frobenius(v, 50));
            if (!IsOne(power(k, norm_exponent))) throw std::logic_error("wrong multiplicative norm");
            const GF2E a = power(k, root_exponent), aq = frobenius(a, 10);
            const GF2E z = a*w+aq*v, b = frobenius(z, 10)+frobenius(z, 30);
            if (aq != a*k || b+frobenius(b, 10) != z ||
                frobenius(a, 50) != a || frobenius(b, 50) != b ||
                a/(beta+u)+b != frobenius(a/(gamma+u)+b, 10))
                throw std::logic_error("prescribed projectivity failed");
            const Matrix matrix = {b, a+b*u, GF2E(1), u};
            Edges edges = expand(target, matrix);
            verify_field_identity(from_integer(p), edges, model);
            if (edges.at(pole_mask)[0] < 50/(NumBits(pole_mask)-1))
                throw std::logic_error("prescribed pole absent from the normed source");
            for (const auto& [mask, exponents] : edges)
                std::cout << row << ' ' << mask << ' ' << exponents[0] << ' ' << exponents[1] << '\n';
            ++row;
        }
        if (!std::cin.eof()) throw std::invalid_argument("invalid pencil record");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
