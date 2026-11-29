// Verify cubic-constant-extension pencils using the existing norm and field arithmetic.
#define main dyadic_checker_main
#include "degree_1229_dyadic.cpp"
#undef main

int main() {
    try {
        ZZ field_mask, ambient_mask;
        if (!(std::cin >> field_mask >> ambient_mask)) return 2;
        GF2X field = from_integer(field_mask), ambient = from_integer(ambient_mask);
        if (deg(field) != 1229 || deg(ambient) != 120 || !IterIrredTest(field) || !IterIrredTest(ambient))
            throw std::invalid_argument("invalid binary field presentation");
        GF2XModulus model(field);
        GF2E::init(ambient);
        ZZ mask;
        while (std::cin >> mask) {
            GF2X parent = from_integer(mask);
            if ((deg(parent) != 8 && deg(parent) != 40) || !IterIrredTest(parent))
                throw std::invalid_argument("invalid quadratic target");
            Matrix matrix;
            for (auto& value : matrix) {
                ZZ packed;
                if (!(std::cin >> packed) || packed < 0 || NumBits(packed) > 120) return 2;
                value = to_GF2E(from_integer(packed));
            }
            vec_GF2E roots = FindRoots(conv<GF2EX>(parent));
            GF2E alpha = roots[0];
            for (const auto& root : roots)
                if (as_integer(rep(root)) < as_integer(rep(alpha))) alpha = root;
            QuadraticTarget target(120);
            target.alpha = alpha;
            target.conjugate = frobenius(alpha, 60);
            GF2EX x;
            SetX(x);
            target.quadratic = (x+alpha)*(x+target.conjugate);
            auto edges = expand(target, matrix);
            GF2X norm;
            power(norm, parent, 120/deg(parent));
            verify_field_identity(norm, edges, model);
            for (const auto& [child, weights] : edges)
                std::cout << mask << " " << child << " " << weights[0] << " " << weights[1] << '\n';
        }
        if (!std::cin.eof()) return 2;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
