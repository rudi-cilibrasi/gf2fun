// Halve an even-degree place of the height-two model over F_1024.
// Build with c++ -O3 -std=c++17 SOURCE -lntl -o place-halves.
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"

namespace {
struct PlaceHalving {
    GF2EX numerator, denominator;
    GF2E scalar;
    std::map<ZZ, long> encodings;

    PlaceHalving(const ZZ& parent, long degree) {
        const GF2E x = to_GF2E(GF2X(1, 1));
        const GF2E primitive = scalar_generator(GF2E::degree());
        GF2E z(1);
        bool found = false;
        for (int k = 0; k < 1023; ++k, z *= primitive) {
            if (!IsZero(power(z, 10) + power(z, 3) + 1)) continue;
            std::vector<GF2E> constants(1024);
            GF2E bit(1);
            for (int j = 0; j < 10; ++j, bit *= z)
                for (int i = 0; i < (1 << j); ++i)
                    constants[(1 << j) + i] = constants[i] + bit;
            GF2E at_root;
            for (long i = degree; i >= 0; --i)
                at_root = at_root*x + constants[conv<long>((parent >> (10*i)) & 1023)];
            if (!IsZero(at_root)) continue;
            if (found) throw std::logic_error("ambiguous constant generator");
            found = true;
            for (long i = 0; i < 1024; ++i)
                encodings.emplace(as_integer(rep(constants[i])), i);
            scalar = primitive;
            SetCoeff(numerator, 0, constants[6]);
            SetCoeff(denominator, 0, constants[246]);
            SetCoeff(denominator, 1, 1);
            SetCoeff(denominator, 2, 1);
        }
        if (!found || encodings.size() != 1024) throw std::logic_error("constant field mismatch");
    }

    // Each published first-level child has a full Frobenius orbit of the specified degree.
    ZZ relative_norm(const GF2E& root, long degree) const {
        GF2EX product, variable;
        set(product);
        SetX(variable);
        GF2E conjugate = root;
        for (long j = 0; j < degree; ++j) {
            product *= variable + conjugate;
            conjugate = frobenius(conjugate, 10);
            if (j+1 < degree && conjugate == root)
                throw std::logic_error("child lies in a proper subfield");
        }
        if (conjugate != root || deg(product) != degree)
            throw std::logic_error("relative norm degree or orbit mismatch");
        ZZ packed;
        for (long j = degree; j >= 0; --j) {
            packed <<= 10;
            packed += encodings.at(as_integer(rep(coeff(product, j))));
        }
        return packed;
    }

    std::vector<std::pair<int, GF2E>> children(const Matrix& matrix, const GF2EX& residual) const {
        const auto& [a,b,c,d] = matrix;
        std::vector<std::pair<int, GF2E>> out;
        auto record = [&](const GF2E& top, const GF2E& bottom) {
            if (!IsZero(bottom)) out.emplace_back(1, top/bottom);
        };
        record(b,a);
        GF2E slope(1);
        for (long j = 0; j < 1023; ++j, slope *= scalar) record(b + slope*d, a + slope*c);
        record(d,c);
        if (deg(residual) == 1) out.emplace_back(-1, ConstTerm(residual)/LeadCoeff(residual));
        return out;
    }

    // Norm the entire split subline in the two variables X and Y=X^1024.
    // Only (m+1)^2 coefficients survive, even though it has up to 1025m roots.
    ZZ source_polynomial(const Matrix& matrix, long m) const {
        const auto& [a,b,c,d] = matrix;
        std::array<GF2E,4> line{b*frobenius(d,10)+d*frobenius(b,10),
                                a*frobenius(d,10)+c*frobenius(b,10),
                                b*frobenius(c,10)+d*frobenius(a,10),
                                a*frobenius(c,10)+c*frobenius(a,10)};
        GF2E leading;
        for (const auto& value : line) if (!IsZero(value)) leading = value;
        if (IsZero(leading)) throw std::logic_error("zero subline");
        for (auto& v : line) v /= leading;
        long width = m+1;
        std::vector<GF2E> grid(width*width);
        grid[0] = 1;
        for (long j=0; j<m; ++j) {
            std::vector<GF2E> next(width*width);
            for (long y=0; y<=j; ++y)
                for (long x=0; x<=j; ++x)
                    for (long l=0; l<4; ++l)
                        next[(y+l/2)*width+x+l%2] += grid[y*width+x]*line[l];
            grid.swap(next);
            for (auto& v : line) v = frobenius(v,10);
        }
        ZZ packed;
        for (auto iter=grid.rbegin(); iter!=grid.rend(); ++iter) {
            packed <<= 10;
            packed += encodings.at(as_integer(rep(*iter)));
        }
        return packed;
    }

    void descend(const GF2E& root, long degree, int levels, long search_limit,
                 const FixedFieldImages* images = nullptr) const {
        QuadraticTarget target(root, 5*degree, numerator, denominator);
        Matrix matrix;
        const long index = find_pencil(target, 0, search_limit, true, matrix, images);
        GF2EX residual;
        if (!index || !target.split_residual(matrix, residual) || deg(residual) > 1 ||
            frobenius(root, 10*degree) != root || root == target.conjugate)
            throw std::logic_error("invalid or missing height-two pencil");
        const auto& [a,b,c,d] = matrix;
        const bool infinity = IsZero(c) || frobenius(a, 10)*c == a*frobenius(c, 10);
        std::cout << "line " << degree << " " << index << " " << 1025-infinity
                  << " " << deg(residual) << '\n';
        if (levels < 0) {
            // The parent and its four matrix coefficients determine the whole
            // source. Check exact degrees without expanding the product.
            const long half = degree/2;
            if (half <= 1 || (half & (half-1)) || deg(residual) != 1)
                throw std::logic_error("expected a dyadic parent and a linear compact factor");
            Matrix conjugated;
            for (size_t i = 0; i < matrix.size(); ++i)
                conjugated[i] = frobenius(matrix[i], 5*half);
            const auto& [aa,bb,cc,dd] = conjugated;
            const GF2E u = b*aa+bb*a, v = b*cc+d*aa+bb*c+dd*a, w = d*cc+dd*c;
            if (IsZero(u) || IsZero(w)) throw std::logic_error("proper subfield at an endpoint");
            LinearImage slope_image(GF2E::degree());
            GF2E slope(1), preimage;
            for (long i = 0; i < 10; ++i, slope *= scalar)
                slope_image.insert(rep(slope*(v+slope*w)), rep(slope));
            if (slope_image.solve(rep(u), preimage)) throw std::logic_error("proper subfield source");
            const GF2E leaf = ConstTerm(residual)/LeadCoeff(residual);
            if (leaf == frobenius(leaf, 5*half)) throw std::logic_error("proper subfield residual");
            if (levels == -1) {
                std::cout << "matrix";
                for (const auto& entry : matrix) std::cout << " " << as_integer(rep(entry));
                std::cout << '\n';
            } else if (levels == -2) {
                const auto points = children(matrix, residual);
                const QuadraticTarget first(points.front().second, 5*half, numerator, denominator);
                const FixedFieldImages shared(first);
                for (const auto& point : points)
                    descend(point.second, half, -3, search_limit, &shared);
            }
            return;
        }
        if (levels == 0) {
            ZZ compact(1);
            if (deg(residual) == 1)
                compact = relative_norm(ConstTerm(residual)/LeadCoeff(residual), degree/2);
            std::cout << "block " << source_polynomial(matrix, degree/2) << " " << compact << '\n';
            return;
        }
        for (const auto& [sign, child] : children(matrix, residual)) {
            const long half = degree/2;
            const ZZ polynomial = relative_norm(child, half);
            std::cout << "child " << sign << " " << polynomial << '\n';
            if (levels > 1) descend(child, half, 0, search_limit);
        }
    }
};
}

#ifndef HEIGHT_TWO_PLACE_HALVES_LIBRARY
int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("usage: place-halves LEVELS LINE_LIMIT");
        const int levels = std::stoi(argv[1]);
        const long limit = std::stol(argv[2]);
        long d;
        ZZ absolute, relative;
        if (levels < -2 || levels > 2 || limit < 1 || !(std::cin >> d >> absolute >> relative) ||
            d <= 0 || d%2 || (levels == 2 && d%4) || relative >> (10*d) != 1)
            throw std::invalid_argument("invalid parent");
        const GF2X f = from_integer(absolute);
        if (deg(f) != 10*d || !IterIrredTest(f)) throw std::logic_error("invalid absolute parent");
        GF2E::init(f);
        std::unique_ptr<FrobeniusMaps> maps;
        if (levels == -2) {
            const long n = 10*d;
            maps = std::make_unique<FrobeniusMaps>(std::vector<long>{
                n, n/2, n/4, n/8, n-10, n/2-10});
            batch_frobenius = maps.get();
        }
        PlaceHalving model(relative, d);
        model.descend(to_GF2E(GF2X(1, 1)), d, levels, limit);
        batch_frobenius = nullptr;
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
#endif
