// Local residue counts for X^n+X^2+1 over a supplied primitive binary field.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

class Bits {
    std::vector<Word> words;
public:
    explicit Bits(Word n) : words((n+63)/64) {}
    bool test(Word i) const { return (words[i/64] >> (i%64)) & 1; }
    void set(Word i) { words[i/64] |= Word(1) << (i%64); }
};

Word inverse(Word x, Word modulus) {
    std::int64_t a = x, b = modulus, u = 1, v = 0;
    while (b) {
        auto q = a/b, t = a%b, w = u-q*v;
        a = b; b = t; u = v; v = w;
    }
    if (a != 1) throw std::logic_error("inverse of a nonunit");
    return u < 0 ? u+modulus : u;
}

// For larger fields store only logarithms with a small polynomial-basis mask.
// Multiplication by the primitive element eventually visits a stored value.
template<class Exponent>
void exclude_roots(int d, Word modulus, Bits& excluded) {
    const Word q = Word(1)<<d, period = q-1;
    const Word stored = Word(1)<<std::min(d, 29);
    std::vector<Exponent> log(stored);
    auto advance = [&](Word x) { return x&(q/2) ? (2*x)^modulus : 2*x; };
    Word x = 1;
    for (Word i = 0; i < period; ++i) {
        if (i && x == 1) throw std::logic_error("the field generator has short period");
        if (x < stored) log[x] = i;
        x = advance(x);
    }
    if (x != 1) throw std::logic_error("the field generator does not have the required period");
    Bits seen(period);
    for (Word i = 1; i < period; ++i) {
        x = advance(x);
        if (seen.test(i)) continue;
        Word j = i;
        do {
            seen.set(j);
            j = 2*j;
            if (j >= period) j -= period;
        } while (j != i);
        Word y = x^1, offset = 0;
        while (y >= stored) { y = advance(y); ++offset; }
        Word logarithm = log[y]+period-offset;
        if (logarithm >= period) logarithm -= period;
        const Word g = std::gcd(i,period), rhs = 2*logarithm;
        if (rhs%g) continue;
        const Word step = period/g;
        const Word inv = inverse(i/g,step);
        const Word n = d <= 32 ? ((rhs/g)%step)*inv%step
            : static_cast<Word>(static_cast<__uint128_t>(rhs/g)*inv%step);
        for (Word k = n; k < period; k += step) excluded.set(k);
    }
}

int main(int argc, char** argv) {
    try {
        if (argc != 4) throw std::invalid_argument("expected degree, primitive modulus and common period");
        int d = std::stoi(argv[1]);
        if (d < 2 || d > 34) throw std::invalid_argument("degree must be between 2 and 34");
        const Word q = Word(1)<<d, period = q-1, modulus = std::stoull(argv[2]), common = std::stoull(argv[3]);
        if (modulus <= q || modulus >= 2*q || !(modulus&1) || !common || period%common)
            throw std::invalid_argument("incompatible field modulus or common period");
        Bits excluded(period);
        if (d <= 32) exclude_roots<std::uint32_t>(d,modulus,excluded);
        else exclude_roots<Word>(d,modulus,excluded);
        Bits nonunit(period);
        Word remaining = period;
        for (Word p = 3; p*p <= remaining; p += 2) {
            if (remaining%p) continue;
            for (Word i = 0; i < period; i += p) nonunit.set(i);
            do { remaining /= p; } while (remaining%p == 0);
        }
        if (remaining > 1) for (Word i = 0; i < period; i += remaining) nonunit.set(i);
        std::vector<Word> all(common), units(common);
        Word r = 0;
        for (Word i = 0; i < period; ++i) {
            if (!excluded.test(i)) {
                ++all[r];
                if (!nonunit.test(i)) ++units[r];
            }
            if (++r == common) r = 0;
        }
        for (Word i = 0; i < common; ++i)
            std::cout << i << ' ' << all[i] << ' ' << units[i] << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
