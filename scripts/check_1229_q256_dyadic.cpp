// Check one degree-halving projectivity per input row. Input uses binary
// polynomial coefficient masks written as decimal integers.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <limits>
#include <string>
#include <stdexcept>
#include <vector>

using namespace NTL;

GF2X polynomial(const ZZ& bits) {
    if (bits < 0) throw std::invalid_argument("negative coefficient mask");
    std::vector<unsigned char> bytes(NumBytes(bits));
    BytesFromZZ(bytes.data(), bits, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

GF2E conjugate(GF2E value, long steps) {
    for (long i = 0; i < steps; ++i) sqr(value, value);
    return value;
}

ZZ as_integer(const GF2X& poly) {
    std::vector<unsigned char> bytes(NumBytes(poly));
    BytesFromGF2X(bytes.data(), poly, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

// Norm each point from the coefficient field of degree m. The signed
// multiplier is inherited from the preceding level of the root expression.
template<typename Record>
void collect(const std::array<GF2E,4>& matrix, const GF2EX& residual, long m, long multiplier, Record record) {
    const auto& [a,b,c,d] = matrix;
    GF2XModulus ambient(GF2E::modulus());
    auto add = [&](const GF2E& value, long sign) {
        GF2X poly = MinPolyMod(rep(value), ambient, m);
        if (m % deg(poly)) throw std::logic_error("invalid point degree");
        record(poly, sign * multiplier * (m / deg(poly)));
    };
    if (deg(residual) > 0)
        for (const auto& value : FindRoots(residual)) add(value, -256);
    auto finite = [&](const GF2E& t) {
        if (!IsZero(a+t*c)) add((b+t*d)/(a+t*c), 1);
    };
    finite(GF2E(0));
    GF2E generator;
    const ZZ exponent = (power2_ZZ(2*m)-1)/255;
    for (long i = 2; ; ++i) {
        generator = power(to_GF2E(polynomial(to_ZZ(i))), exponent);
        if (!IsOne(power(generator, 85)) && !IsOne(power(generator, 51))
                && !IsOne(power(generator, 15))) break;
    }
    GF2E slope(1);
    for (long i = 0; i < 255; ++i, slope *= generator) finite(slope);
    if (!IsZero(c)) add(d/c, 1);
}

void check_aggregate(const std::map<ZZ,long>& leaves, const GF2XModulus& field,
                     const GF2X& root) {
    std::map<long, GF2X> products;
    std::map<long, long> degrees;
    for (const auto& [mask, e] : leaves) {
        if (!e) continue;
        auto it = products.try_emplace(e, GF2X(0,1)).first;
        GF2X child = polynomial(mask);
        ++degrees[deg(child)];
        MulMod(it->second, it->second, child, field);
    }
    GF2X lhs = PowerMod(root, 65536, field), rhs(0,1);
    for (const auto& [e, value] : products) {
        if (e > 0) MulMod(rhs, rhs, PowerMod(value, e, field), field);
        else MulMod(lhs, lhs, PowerMod(value, -e, field), field);
    }
    const std::map<long,long> expected{{1,1},{64,68644},{128,137288}};
    if (lhs != rhs || degrees != expected) throw std::logic_error("expanded root identity failed");
}

using Matrix = std::array<GF2E, 4>;

bool split_pencil(const Matrix& matrix, long m, GF2EX& residual) {
    for (const auto& entry : matrix)
        if (entry != conjugate(entry, m)) return false;
    const auto& [a,b,c,d] = matrix;
    if (IsZero(a*d+b*c)) return false;
    GF2EX t;
    SetX(t);
    const GF2EX h1 = sqr(t), h0 = power(t, 6) + power(t, 5) + h1 + t + 1;
    const GF2E z = to_GF2E(GF2X(1, 1));
    const GF2EX quadratic = (t + z) * (t + conjugate(z, m));
    const GF2EX compact = (a*h0+b*h1)*(conjugate(c,8)*t+conjugate(d,8))
                        + (c*h0+d*h1)*(conjugate(a,8)*t+conjugate(b,8));
    GF2EX remainder;
    DivRem(residual, remainder, compact, quadratic);
    if (!IsZero(remainder) || IsZero(residual)) return false;
    MakeMonic(residual);
    if (deg(residual) <= 1) return true;
    GF2EXModulus modulus(residual);
    GF2EX fixed = t;
    for (long i = 0; i < m; ++i) SqrMod(fixed, fixed, modulus);
    return fixed == t;
}

void check(const GF2X& parent, const std::array<ZZ, 4>& entries,
           std::map<ZZ,long>* leaves, long multiplier) {
    long degree = deg(parent), m = degree / 2;
    if ((degree != 512 && degree != 256 && degree != 128 && degree != 96) || !IterIrredTest(parent))
        throw std::invalid_argument("invalid parent polynomial");
    GF2E::init(parent);
    Matrix matrix;
    for (size_t i = 0; i < matrix.size(); ++i) {
        const GF2X value = polynomial(entries[i]);
        if (deg(value) >= degree) throw std::invalid_argument("invalid field element");
        matrix[i] = to_GF2E(value);
    }
    GF2EX residual;
    if (!split_pencil(matrix, m, residual)) throw std::invalid_argument("invalid degree-halving pencil");
    if (leaves) collect(matrix, residual, m, multiplier, [&](const GF2X& p, long e) {
        (*leaves)[as_integer(p)] += e;
    });
}

// Store binary Gaussian elimination pivots and their preimages.
class BinaryImage {
    std::vector<GF2X> pivots, preimages;
public:
    explicit BinaryImage(long dimension) : pivots(dimension), preimages(dimension) {}

    bool reduce(GF2X image, GF2X& preimage, bool insert) {
        while (!IsZero(image)) {
            const long pivot = deg(image);
            if (IsZero(pivots[pivot])) {
                if (insert) {
                    pivots[pivot] = image;
                    preimages[pivot] = preimage;
                }
                return false;
            }
            image += pivots[pivot];
            preimage += preimages[pivot];
        }
        return true;
    }
};

// Coordinates sending the ordered triple (first,second,third) to (0,infinity,1).
Matrix coordinates(const GF2E& first, const GF2E& second, const GF2E& third) {
    return {third+second, first*(third+second), third+first, second*(third+first)};
}

bool check_image(const Matrix& input, const GF2E& image, Matrix& matrix, GF2EX& residual) {
    const GF2E other = conjugate(image, 64), next = conjugate(image, 8);
    if (image == other || image == next || other == next) return false;
    const auto [a,b,c,d] = input;
    const auto [e,f,g,h] = coordinates(image, other, next);
    matrix = {h*a+f*c, h*b+f*d, g*a+e*c, g*b+e*d};
    for (const auto& entry : matrix) {
        if (IsZero(entry)) continue;
        const GF2E scale = inv(entry);
        for (auto& value : matrix) value *= scale;
        return split_pencil(matrix, 64, residual);
    }
    return false;
}

void check_third(const GF2X& parent, long index, Matrix& matrix, GF2EX& residual) {
    if (deg(parent) != 128 || !IterIrredTest(parent) || index <= 0 || index > 8192)
        throw std::invalid_argument("invalid third-level input");
    GF2E::init(parent);
    const GF2E z = to_GF2E(GF2X(1,1)), zbar = conjugate(z,64);
    const GF2E gamma = conjugate(z,120), beta = power(z,4)+power(z,3)+1+inv(z)+inv(sqr(z));
    const GF2E gbar = conjugate(gamma,64), bbar = conjugate(beta,64);
    if (IsZero((gamma+gbar)*(beta+bbar)*(gamma+beta)*(gbar+beta)))
        throw std::invalid_argument("degenerate input triple");
    const Matrix input = coordinates(gamma, gbar, beta);
    const GF2E invariant = (gamma+beta)*(gbar+bbar)/((gamma+gbar)*(beta+bbar));
    GF2E power_z = z, power_bar = zbar, generator = power_z+power_bar;
    while (conjugate(generator,32) == generator) {
        power_z *= z;
        power_bar *= zbar;
        generator = power_z + power_bar;
    }
    const GF2E v = power(generator,index), delta = v+conjugate(v,8);
    if (IsZero(delta)) throw std::invalid_argument("zero third-level displacement");

    // With B=t+tbar and D=t+t^q, solve the two binary-linear equations
    // B+B^q=delta and D^2+delta*D=invariant*(B^2+delta*B).
    BinaryImage equations(256), translations(128);
    std::vector<GF2E> directions;
    const GF2E zq = conjugate(z,8), zbarq = conjugate(zbar,8);
    GF2E t(1), tq(1), tbar(1), tbarq(1);
    for (long j = 0; j < 128; ++j) {
        const GF2E b = t+tbar, d = t+tq;
        const GF2E first = b+tq+tbarq, second = sqr(d)+delta*d+invariant*(sqr(b)+delta*b);
        GF2X lift(j,1);
        if (equations.reduce(rep(first)+(rep(second)<<128), lift, true)) {
            const GF2E kernel = to_GF2E(lift);
            GF2X unused;
            if (!translations.reduce(rep(kernel+conjugate(kernel,8)), unused, true))
                directions.push_back(kernel);
        }
        t *= z;
        tq *= zq;
        tbar *= zbar;
        tbarq *= zbarq;
    }
    GF2X lift;
    if (!equations.reduce(rep(delta), lift, false)) throw std::invalid_argument("seed has no preimage");
    if (directions.size() >= std::numeric_limits<unsigned long>::digits)
        throw std::invalid_argument("kernel too large to enumerate");
    GF2E image = to_GF2E(lift);
    const unsigned long count = 1UL << directions.size();
    for (unsigned long j = 0; j < count; ++j) {
        if (j) image += directions[__builtin_ctzl(j)];
        if (check_image(input, image, matrix, residual)) return;
    }
    throw std::invalid_argument("seed has no split projectivity");
}

// Store the leading term implicitly so each degree-64 mask fits in one word.
class ThirdProduct {
    std::map<long, std::vector<std::pair<uint64_t,long>>> terms;
public:
    void add(const GF2X& poly, long exponent) {
        long d = deg(poly);
        if (d < 1 || d > 64 || 64 % d) throw std::invalid_argument("invalid final degree");
        GF2X lower = poly + GF2X(d,1);
        std::array<unsigned char,8> bytes{};
        BytesFromGF2X(bytes.data(), lower, 8);
        uint64_t mask = 0;
        for (int i = 7; i >= 0; --i) mask = (mask<<8) | bytes[i];
        terms[d].emplace_back(mask, exponent);
    }

    void verify(const GF2X& root, const GF2XModulus& field, std::ostream* masks) {
        std::map<long,GF2X> products;
        std::map<long,long> degrees;
        for (auto& [d, entries] : terms) {
            if (d == 64 && entries.size() != 36038100)
                throw std::logic_error("incorrect degree-64 factor count");
            std::sort(entries.begin(), entries.end());
            for (size_t i = 0; i < entries.size();) {
                uint64_t mask = entries[i].first;
                long exponent = 0;
                do { exponent += entries[i++].second; } while (i < entries.size() && entries[i].first == mask);
                if (!exponent) continue;
                ++degrees[d];
                std::array<unsigned char,8> bytes{};
                for (auto& byte : bytes) { byte = static_cast<unsigned char>(mask); mask >>= 8; }
                if (d == 1 && (bytes[0] != 0 || exponent != -4286578688LL))
                    throw std::logic_error("incorrect coordinate power");
                if (masks && d == 64)
                    for (auto it = bytes.rbegin(); it != bytes.rend(); ++it) masks->put(static_cast<char>(*it));
                GF2X p = GF2XFromBytes(bytes.data(), bytes.size());
                SetCoeff(p,d);
                auto it = products.try_emplace(exponent, GF2X(0,1)).first;
                MulMod(it->second, it->second, p, field);
            }
        }
        GF2X lhs = PowerMod(root, 16777216, field), rhs(0,1);
        for (const auto& [exponent, p] : products) {
            if (exponent > 0) MulMod(rhs, rhs, PowerMod(p, exponent, field), field);
            else MulMod(lhs, lhs, PowerMod(p, -exponent, field), field);
        }
        const std::map<long,long> expected{{1,1},{64,36038100}};
        if (lhs != rhs || degrees != expected)
            throw std::logic_error("expanded third-level field identity or degree count failed");
        std::cerr << "Third-level product checked. Distinct irreducibles by degree";
        for (const auto& [d,n] : degrees) std::cerr << ' ' << d << '=' << n;
        std::cerr << '\n';
    }
};

int main(int argc, char** argv) {
    const bool multiply = argc >= 2 && argc <= 3 && std::string(argv[1]) == "--multiply-third";
    const bool third = multiply || (argc == 2 && std::string(argv[1]) == "--third");
    const bool expand = third || (argc == 2 && std::string(argv[1]) == "--expand");
    if (argc != 1 && !expand) return 2;
    std::ofstream masks;
    if (multiply && argc == 3) {
        masks.open(argv[2], std::ios::binary);
        if (!masks) throw std::runtime_error("cannot open final mask output");
    }
    ZZ model, root, parent;
    std::map<ZZ,long> leaves;
    if (expand) {
        long offset;
        if (!(std::cin >> model >> root >> offset)) throw std::invalid_argument("incomplete aggregate input");
        leaves[to_ZZ(2)] = offset;
    }
    long count = 0;
    while (std::cin >> parent) {
        if (third && IsZero(parent)) break;
        std::array<ZZ, 4> matrix;
        for (ZZ& entry : matrix)
            if (!(std::cin >> entry)) throw std::invalid_argument("incomplete matrix");
        const GF2X modulus = polynomial(parent);
        long multiplier = 0;
        if (expand) {
            if (!(std::cin >> multiplier)) throw std::invalid_argument("missing signed weight");
            leaves[to_ZZ(2)] += 256 * multiplier * deg(modulus);
        }
        check(modulus, matrix, expand ? &leaves : nullptr, multiplier);
        ++count;
    }
    if (expand) check_aggregate(leaves, GF2XModulus(polynomial(model)), polynomial(root));
    if (third) {
        ThirdProduct product;
        long coordinate = 0;
        for (const auto& [mask, exponent] : leaves) {
            if (!exponent) continue;
            if (NumBits(mask) != 129) {
                if (multiply) product.add(polynomial(mask), 256*exponent);
                continue;
            }
            long index;
            if (!(std::cin >> index)) throw std::invalid_argument("missing third-level seed");
            Matrix matrix;
            GF2EX residual;
            check_third(polynomial(mask), index, matrix, residual);
            if (multiply) {
                coordinate += 256*128*exponent;
                collect(matrix, residual, 64, exponent, [&](const GF2X& p, long e) { product.add(p, e); });
            }
        }
        if (multiply) {
            product.add(GF2X(1,1), coordinate);
            product.verify(polynomial(root), GF2XModulus(polynomial(model)), argc == 3 ? &masks : nullptr);
            if (argc == 3 && !masks.flush()) throw std::runtime_error("cannot write final masks");
        }
        std::string extra;
        if (std::cin >> extra) throw std::invalid_argument("extra third-level input");
    }
    std::cout << count << '\n';
}
