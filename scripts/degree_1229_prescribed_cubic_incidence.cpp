// Exact incidence of selected degree-60 binary places in a degree-120 dyadic pencil.
// Build with the NTL flags for degree_1229_dyadic.cpp, adding -mpclmul -msse4.1.
#define main dyadic_command_line
#include "degree_1229_dyadic.cpp"
#undef main

#include <cstdint>
#include <fstream>
#include <immintrin.h>
#include <unordered_map>

using Word = std::uint64_t;
using Wide = unsigned __int128;

// Newton sums of a monic polynomial of even degree 60 in characteristic two.
// Bit j of the output is the trace of the j-th power of a root, for j=0,...,59.
Word trace_bits(Word polynomial) {
    Word result = 0;
    for (int j = 1; j < 60; ++j) {
        int bit = (j & 1) & (polynomial >> (60-j));
        for (int i = 1; i < j; ++i)
            bit ^= (polynomial >> (60-i)) & (result >> (j-i)) & 1;
        result |= Word(bit & 1) << j;
    }
    return result;
}

Wide carryless(Word a, Word b) {
    const auto v = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    return (Wide(Word(_mm_extract_epi64(v,1))) << 64) | Word(_mm_cvtsi128_si64(v));
}

struct HalfField {
    static constexpr Word mask = (Word(1)<<60)-1;
    LinearImage coordinates{120};
    Word low, reciprocal, trace;

    explicit HalfField(const GF2E& generator) {
        GF2E v(1);
        for (int i = 0; i < 60; ++i, v *= generator)
            if (!coordinates.insert(rep(v), GF2X(i,1)))
                throw std::logic_error("nongenerating half-field element");
        low = bits(v);
        GF2X modulus = from_integer(to_ZZ(low));
        SetCoeff(modulus,60);
        reciprocal = conv<Word>(as_integer(GF2X(120,1)/modulus)) & mask;
        trace = trace_bits(low | (Word(1)<<60));
    }

    Word bits(const GF2E& v) const {
        GF2E z;
        if (!coordinates.solve(rep(v),z)) throw std::logic_error("element outside half field");
        return conv<Word>(as_integer(rep(z)));
    }

    Word multiply(Word a, Word b) const {
        Wide z = carryless(a,b);
        Word h = z >> 60, q = h ^ (carryless(h,reciprocal)>>60);
        return Word(z ^ carryless(q,low)) & mask;
    }

    Word inverse(Word a) const {
        if (!a) throw std::logic_error("zero inverse");
        Word b = low | (Word(1)<<60), u = 1, v = 0;
        while (a != 1) {
            int shift = __builtin_clzll(b)-__builtin_clzll(a);
            if (shift < 0) { std::swap(a,b); std::swap(u,v); shift = -shift; }
            a ^= b<<shift;
            u ^= v<<shift;
        }
        return u;
    }
};

struct Targets {
    static constexpr int depth = 16;
    std::vector<Word> masks;
    int degree = 0;
    std::vector<GF2X> short_targets, q_powers, next_powers;
    std::vector<bool> prefixes = std::vector<bool>(1<<(depth+1));
    std::unordered_map<int,std::vector<int>> at_leaf;

    explicit Targets(const char* filename) {
        std::ifstream file(filename);
        Word m;
        while (file >> m) {
            GF2X binary = from_integer(to_ZZ(m));
            int d = deg(binary);
            if ((d != 60 && d != 40) || (degree && degree != d) || !IterIrredTest(binary))
                throw std::invalid_argument("invalid target");
            degree = d;
            if (d == 40) {
                GF2X r = PowerMod(GF2X(1,1),1024,binary);
                short_targets.push_back(binary);
                q_powers.push_back(r);
                next_powers.push_back(MulMod(r,GF2X(1,1),binary));
                masks.push_back(m);
                continue;
            }
            Word trace = trace_bits(m);
            int path = 1;
            for (int i = 0; i < depth; ++i) {
                path = 2*path + ((trace>>(2*i+1))&1);
                prefixes[path] = true;
            }
            at_leaf[path].push_back(masks.size());
            masks.push_back(m);
        }
        if (!file.eof() || masks.empty()) throw std::invalid_argument("invalid mask file");
    }

    // The trace tuple only rejects points. A positive test always evaluates the polynomial.
    void record(Word z, const HalfField& field, std::vector<int>& count) const {
        Word square = field.multiply(z,z), power = z;
        int path = 1;
        for (int i = 0; i < depth; ++i) {
            path = 2*path + __builtin_parityll(power & field.trace);
            if (!prefixes[path]) return;
            power = field.multiply(power,square);
        }
        for (int i : at_leaf.at(path)) {
            Word value = 1;
            for (int j = 59; j >= 0; --j)
                value = field.multiply(value,z) ^ ((masks[i]>>j)&1);
            if (!value) ++count[i];
        }
    }
};

std::vector<int> source_counts(const Matrix& matrix, const Targets& targets, const HalfField& field) {
    const auto [aa,bb,cc,dd] = matrix;
    Word a = field.bits(aa), b = field.bits(bb), c = field.bits(cc), d = field.bits(dd);
    Word numerator[1024], denominator[1024], prefix[1024], product = 1;
    numerator[0] = b;
    denominator[0] = a;
    GF2E generator = scalar_generator(120), t(1);
    for (int i = 0; i < 10; ++i, t *= generator) {
        Word h = field.bits(t), ch = field.multiply(c,h), dh = field.multiply(d,h);
        for (int j = 0; j < (1<<i); ++j) {
            numerator[j+(1<<i)] = numerator[j]^dh;
            denominator[j+(1<<i)] = denominator[j]^ch;
        }
    }
    for (int i = 0; i < 1024; ++i) {
        prefix[i] = product;
        if (denominator[i]) product = field.multiply(product,denominator[i]);
    }
    std::vector<int> counts(targets.masks.size());
    Word inverse = field.inverse(product);
    for (int i = 1024; i-- > 0;) {
        if (!denominator[i]) continue;
        targets.record(field.multiply(field.multiply(inverse,prefix[i]),numerator[i]),field,counts);
        inverse = field.multiply(inverse,denominator[i]);
    }
    if (inverse != 1) throw std::logic_error("batch inversion failed");
    if (c) targets.record(field.multiply(d,field.inverse(c)),field,counts);
    return counts;
}

// For the one degree-40 denominator mask, count its roots by polynomial gcd.
// This uses the coefficients of the same split projective line without enumerating it.
void small_counts(const Matrix& matrix, const Targets& targets, const GF2EX& residual,
                  std::vector<int>& left, std::vector<int>& right) {
    const auto [a,b,c,d] = matrix;
    GF2E aq = frobenius(a,10), bq = frobenius(b,10), cq = frobenius(c,10), dq = frobenius(d,10);
    GF2E high = a*cq+aq*c, middle = b*cq+aq*d, low = a*dq+bq*c, constant = b*dq+bq*d;
    for (size_t i = 0; i < targets.masks.size(); ++i) {
        GF2EX binary, source;
        const GF2X& minimal = targets.short_targets[i];
        for (int j = 0; j <= deg(minimal); ++j) {
            if (IsOne(coeff(minimal,j))) SetCoeff(binary,j,1);
            GF2E value;
            if (IsOne(coeff(targets.next_powers[i],j))) value += high;
            if (IsOne(coeff(targets.q_powers[i],j))) value += middle;
            if (j == 1) value += low;
            if (j == 0) value += constant;
            SetCoeff(source,j,value);
        }
        left[i] = deg(GCD(binary,source));
        right[i] = deg(GCD(binary,residual));
    }
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::invalid_argument("supply a file of decimal binary masks");
        Targets targets(argv[1]);
        ZZ parent;
        long line, weight;
        while (std::cin >> parent >> line >> weight) {
            GF2X modulus = from_integer(parent);
            if (deg(modulus) != 2*targets.degree) throw std::logic_error("wrong parent degree");
            GF2E::init(modulus);
            QuadraticTarget target(deg(modulus));
            Matrix matrix;
            if (line) {
                if (find_pencil(target,line-1,1,true,matrix) != line)
                    throw std::logic_error("invalid indexed pencil");
            } else {
                for (auto& entry : matrix) {
                    ZZ value;
                    if (!(std::cin >> value)) throw std::invalid_argument("missing matrix entry");
                    entry = to_GF2E(from_integer(value));
                    if (frobenius(entry,targets.degree) != entry)
                        throw std::invalid_argument("matrix outside half field");
                }
            }
            GF2EX residual;
            if (!target.split_residual(matrix,residual)) throw std::logic_error("unsplit residual");
            std::vector<int> left(targets.masks.size()), right(targets.masks.size());
            if (targets.degree == 40) {
                small_counts(matrix,targets,residual,left,right);
            } else {
                HalfField field(target.alpha+target.conjugate);
                left = source_counts(matrix,targets,field);
                for (const auto& root : FindRoots(residual))
                    targets.record(field.bits(root),field,right);
            }
            for (size_t i = 0; i < targets.masks.size(); ++i)
                if (left[i] || right[i])
                    std::cout << parent << " " << targets.masks[i] << " " << line << " "
                              << weight << " " << left[i] << " " << right[i] << '\n';
        }
        if (!std::cin.eof()) throw std::invalid_argument("incomplete input");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
