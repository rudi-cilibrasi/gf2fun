// Exhaust the linear Hermitian pencils and finite fibres through F4-polynomials
// of degree 18. Inputs are irreducible factors from the norm-denominator replay.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>

#include <array>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

using namespace NTL;
using Word = unsigned long;
static_assert(std::numeric_limits<Word>::digits >= 36);

GF2X binary_polynomial(Word v) {
    GF2X result;
    for (long i = 0; v; ++i, v >>= 1)
        if (v & 1) SetCoeff(result, i);
    return result;
}

Word coefficients(const GF2E& value) {
    return IsZero(value) ? 0 : rep(value).xrep[0];
}

GF2E frobenius(GF2E value, int n) {
    for (int i = 0; i < n; ++i) sqr(value, value);
    return value;
}

// Remove every conjugate of the prescribed relative quadratic, including
// repeated copies. All remaining irreducible factors must be linear over k.
int target_multiplicity(GF2EX compact, GF2E root, GF2EX& leftover) {
    GF2EX y;
    SetX(y);
    int multiplicity = 0;
    if (IsZero(compact)) throw std::logic_error("zero compact equation");
    for (int i = 0; i < 9; ++i) {
        const GF2EX quad = (y + root)*(y + frobenius(root, 18));
        while (deg(compact) >= 2) {
            GF2EX quotient, remainder;
            DivRem(quotient, remainder, compact, quad);
            if (!IsZero(remainder)) break;
            compact = quotient;
            ++multiplicity;
        }
        root = sqr(sqr(root));
    }
    if (!multiplicity) throw std::logic_error("missing target in its pencil");
    if (deg(compact) < 1) return multiplicity;
    MakeMonic(compact);
    GF2EXModulus divisor(compact);
    GF2EX x = y % compact;
    for (int i = 0; i < 18; ++i) SqrMod(x, x, divisor);
    const GF2EX roots = GCD(compact, x+y);
    while (deg(compact) > 0) {
        const auto shared = GCD(roots, compact);
        if (deg(shared) < 1) { leftover=compact; break; }
        compact /= shared;
    }
    return multiplicity;
}

// Multiply the shortest orbit of the residual under coefficientwise fourth
// powers, then encode its coefficient conjugate as an F4 polynomial.
void neighbour(const GF2EX& residual, const GF2E& omega) {
    const long r = deg(residual);
    if (r != 2 && r != 3) throw std::logic_error("residual degree outside {2,3}");
    GF2EX product, current = residual;
    set(product);
    int orbit = 0;
    do {
        product *= current;
        for (long i = 0; i < r; ++i) SetCoeff(current,i,sqr(sqr(coeff(current,i))));
        if (++orbit > 9) throw std::logic_error("residual outside k");
    } while (current != residual);
    Word a = 0, b = 0;
    for (long i = 0; i <= deg(product); ++i) {
        const auto c = coeff(product,i);
        if (c == 1 || c == omega) a |= Word(1) << i;
        if (c == omega || c == omega+1) b |= Word(1) << i;
        if (c != 0 && c != 1 && c != omega && c != omega+1)
            throw std::logic_error("residual norm outside F4");
    }
    std::cout << r << ' ' << a << ' ' << b << ' ';
}

int leading_bit(Word bits) {
    return std::numeric_limits<Word>::digits - 1 - __builtin_clzl(bits);
}

bool insert_basis(std::array<Word, 36>& basis, Word value) {
    while (value) {
        const int j = leading_bit(value);
        if (!basis[j]) {
            basis[j] = value;
            return true;
        }
        value ^= basis[j];
    }
    return false;
}

bool terminal(Word a_bits, Word b_bits, const std::string& mode) {
    const GF2X a = binary_polynomial(a_bits), b = binary_polynomial(b_bits);
    const auto f = sqr(a) + a*b + sqr(b);
    if (deg(f) != 36 || !IterIrredTest(f)) throw std::runtime_error("invalid degree-18 input");
    GF2E::init(f);
    // z is a root of the F4 coefficient conjugate of the input polynomial.
    const GF2E omega = to_GF2E((a+b) % f)/to_GF2E(b), z = to_GF2E(GF2X(1,1));
    GF2EX y, h0;
    SetX(y);
    for (int j = 0; j <= 4; ++j) {
        const int coefficient = (669 >> (2*j)) & 3;
        SetCoeff(h0,j,GF2E(coefficient & 1) + (coefficient >> 1)*omega);
    }
    const auto h1 = sqr(y)+y;
    const GF2E u = eval(h0,z)/(sqr(z)+z);
    const bool isolated_only = mode == "--isolated", neighbours = mode == "--neighbors";
    auto classify = [&](const GF2EX& compact, char family, GF2E A, GF2E B, GF2E C) {
        GF2EX leftover;
        const int count = target_multiplicity(compact,z,leftover);
        const bool has_neighbour = !IsZero(leftover);
        if (mode != "--all" && neighbours != has_neighbour) return false;
        std::cout << family << ' ' << coefficients(A) << ' ' << coefficients(B)
                  << ' ' << coefficients(C) << ' ' << count << ' ';
        if (has_neighbour) neighbour(leftover,omega);
        return true;
    };
    if (frobenius(u,18) == u) {
        if (isolated_only) return false;
        return classify(h0+u*h1,'V',u,GF2E(0),GF2E(0));
    }

    // Traces down from F_(2^36) span k and F_q. Choose their binary bases
    // in ascending monomial order, fixing the representation of each witness.
    std::array<GF2E,36> variables;
    int next = 0;
    for (int bits : {9,18}) {
        std::array<Word,36> basis{};
        const int end = next + bits;
        for (int h = 0; h < 36 && next < end; ++h) {
            auto trace = to_GF2E(GF2X(h,1));
            trace += frobenius(trace,18);
            if (bits == 9) trace += frobenius(trace,9);
            if (insert_basis(basis,coefficients(trace))) variables[next++] = trace;
        }
        if (next != end) throw std::logic_error("incomplete subfield basis");
    }
    for (int i = 0; i < 9; ++i) variables[27+i] = variables[i];

    // A z u + B u + B^q z + C = 0 with A,C in F_q and B in k.
    std::array<Word,36> image{}, preimage{};
    for (int i = 0; i < 36; ++i) {
        const GF2E v = variables[i];
        const auto column = i < 9 ? v*z*u : i < 27 ? v*u+frobenius(v,9)*z : v;
        Word value = coefficients(column), combination = Word(1) << i;
        while (value) {
            const int j = leading_bit(value);
            if (!image[j]) {
                image[j] = value;
                preimage[j] = combination;
                break;
            }
            value ^= image[j];
            combination ^= preimage[j];
        }
        if (value) continue;
        if (isolated_only) return false;
        GF2E A, B, C;
        for (int j = 0; j < 36; ++j)
            if ((combination >> j) & 1) (j < 9 ? A : j < 27 ? B : C) += variables[j];
        const GF2E conjugate = frobenius(B,9);
        if (IsZero(A*C + B*conjugate)) throw std::logic_error("rank-one form at nonrational coordinates");
        const auto compact = (A*y+B)*h0 + (conjugate*y+C)*h1;
        // Uniqueness up to F_q scaling follows from the subline intersection theorem.
        return classify(compact,IsZero(A) ? 'A' : 'C',A,B,C);
    }
    return isolated_only;
}

int main(int argc, char** argv) {
    const std::string mode = argc > 1 ? argv[1] : "";
    if (!mode.empty() && mode != "--isolated" && mode != "--neighbors" && mode != "--all")
        throw std::runtime_error("unknown mode");
    Word a,b;
    while (std::cin >> a >> b)
        if (terminal(a,b,mode)) std::cout << a << ' ' << b << '\n';
    if (!std::cin.eof()) throw std::runtime_error("malformed input");
}
