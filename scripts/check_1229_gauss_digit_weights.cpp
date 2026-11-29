// Build with -O3 -mavx2 -std=c++17 and link against NTL, GMP and pthread.
#include <NTL/GF2X.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int degree = 1229, prime = 2459, words = 20, lanes = 256, threshold = 512;
using Word = std::uint64_t;
using Bits = std::array<Word, words>;
using Vector = Word __attribute__((vector_size(32)));
int logarithm[prime], representative[degree];

void setup() {
    std::fill_n(logarithm, prime, -1);
    int u = 1;
    for (int i = 0; i < degree; ++i) {
        if (logarithm[u] != -1) throw std::runtime_error("short signed orbit");
        logarithm[u] = logarithm[prime-u] = i;
        representative[i] = u;
        u = 2*u % prime;
    }
}

int bit(const Bits& v, int i) { return (v[i/64] >> (i%64)) & 1; }
void set(Bits& v, int i) { v[i/64] |= Word(1) << (i%64); }
int weight(const Bits& v) {
    int count = 0;
    for (Word w : v) count += __builtin_popcountll(w);
    return count;
}

// A single direct computation in residue order serves the controls and exceptions.
Bits transform(const Bits& r, int s, bool divide) {
    Bits result{};
    if (!divide) {
        for (int j = 0; j < degree; ++j) if (bit(r,j)) {
            for (int u : {(representative[j]+s)%prime, (representative[j]+prime-s)%prime})
                if (u) result[logarithm[u]/64] ^= Word(1) << (logarithm[u]%64);
        }
    } else {
        int parity = 0;
        for (int j = 1; j <= degree; ++j) {
            parity ^= bit(r,logarithm[((2*j-1)*s)%prime]);
            if (parity) set(result,logarithm[(2*j*s)%prime]);
        }
    }
    return result;
}

inline void full_adder(Vector& high, Vector& low, Vector a, Vector b, Vector c) {
    const Vector t = a^b;
    low = t^c;
    high = (a&b) | (t&c);
}

// Sum bit columns for 256 independent inputs. Sixteen unit-weight words
// update the four low bit planes and produce one word of weight sixteen.
inline Vector accumulate16(const Vector* v, Vector* digit) {
    Vector two_a, two_b, four_a, four_b, eight_a, eight_b, carry;
    full_adder(two_a, digit[0], digit[0], v[0], v[1]);
    full_adder(two_b, digit[0], digit[0], v[2], v[3]);
    full_adder(four_a, digit[1], digit[1], two_a, two_b);
    full_adder(two_a, digit[0], digit[0], v[4], v[5]);
    full_adder(two_b, digit[0], digit[0], v[6], v[7]);
    full_adder(four_b, digit[1], digit[1], two_a, two_b);
    full_adder(eight_a, digit[2], digit[2], four_a, four_b);
    full_adder(two_a, digit[0], digit[0], v[8], v[9]);
    full_adder(two_b, digit[0], digit[0], v[10], v[11]);
    full_adder(four_a, digit[1], digit[1], two_a, two_b);
    full_adder(two_a, digit[0], digit[0], v[12], v[13]);
    full_adder(two_b, digit[0], digit[0], v[14], v[15]);
    full_adder(four_b, digit[1], digit[1], two_a, two_b);
    full_adder(eight_b, digit[2], digit[2], four_a, four_b);
    full_adder(carry, digit[3], digit[3], eight_a, eight_b);
    return carry;
}

Vector at_most_512(const Vector* values) {
    Vector digits[12]{}, sixteen[80]{}, two_fifty_six[16]{};
    for (int i=0; i<77; ++i) sixteen[i] = accumulate16(values+16*i, digits);
    for (int i=0; i<5; ++i) two_fifty_six[i] = accumulate16(sixteen+16*i, digits+4);
    accumulate16(two_fifty_six, digits+8);
    Vector bottom{};
    for (int i=0; i<9; ++i) bottom |= digits[i];
    return ~digits[10] & (~digits[9] | ~bottom);
}

Bits translate(Bits r) {
    for(auto& word:r) word = ~word;
    r.back() &= (Word(1) << (degree%64))-1;
    return r;
}

NTL::GF2X cyclotomic() {
    NTL::GF2X p;
    for(int i=0;i<prime;++i) NTL::SetCoeff(p,i);
    return p;
}

NTL::GF2X laurent(const Bits& r) {
    NTL::GF2X f;
    for(int j=0;j<degree;++j) if (bit(r,j)) {
        NTL::SetCoeff(f,representative[j]);
        NTL::SetCoeff(f,prime-representative[j]);
    }
    return f;
}

void invert_translations(Bits& first, Bits& second) {
    static const NTL::GF2XModulus modulus(cyclotomic());
    const auto denominator = laurent(translate(first)) % modulus;
    const auto inverse = NTL::InvMod(denominator,modulus.val());
    const bool constant = NTL::IsOne(NTL::coeff(inverse,0));
    Bits value{};
    for(int j=0;j<degree;++j) {
        const int u = representative[j];
        const bool positive = NTL::IsOne(NTL::coeff(inverse,u));
        if(positive!=NTL::IsOne(NTL::coeff(inverse,prime-u)))
            throw std::runtime_error("nonsymmetric inverse");
        if(positive!=constant) set(value,j);
    }
    const Bits other = translate(value);
    if (!NTL::IsOne(NTL::MulMod(denominator,laurent(value)%modulus,modulus)) ||
        !NTL::IsOne(NTL::MulMod(laurent(translate(second))%modulus,laurent(other)%modulus,modulus)))
        throw std::runtime_error("incorrect reciprocal translations");
    first=value;
    second=other;
}

struct Summary {
    int rows = 0, least = degree+1, most_low_divisors = 0;
    long low_multiples = 0, low_quotients = 0, low_secondary = 0;
    int longest = 0, run_s = 0;
    long run_root = -1;
};

void survey(const Bits* roots, int count, long first, Summary& out, bool control=false) {
    // Expand normal-coordinate columns into symmetric residue columns.
    alignas(32) Vector support[prime]{}, mult[1232]{}, quot[1232]{};
    for (int j=0; j<degree; ++j) {
        Vector column{};
        for (int i=0; i<count; ++i)
            column[i/64] |= Word(bit(roots[i],j)) << (i%64);
        support[representative[j]] = support[prime-representative[j]] = column;
    }
    Vector valid{};
    for (int i=0; i<count; ++i) valid[i/64] |= Word(1) << (i%64);
    int low_divisions[lanes]{};
    for (int s=1; s<=degree; ++s) {
        // The high Dickson coefficients in the power basis of a_(2s) occur
        // at s, 3s, 5s, ... up to sign. Count their common initial run.
        Vector equal = valid;
        int pos = s;
        for (int length=1; length<=degree; ++length) {
            equal &= ~(support[s]^support[pos]);
            if (!(equal[0]|equal[1]|equal[2]|equal[3])) break;
            if (length>out.longest) {
                int lane=0;
                while (!equal[lane]) ++lane;
                out.longest=length;
                out.run_s=s;
                out.run_root=first+64*lane+__builtin_ctzll(equal[lane]);
            }
            pos += 2*s;
            if (pos>=prime) pos-=prime;
        }
        Vector previous = support[s], prefix{};
        int u = s, step = 2*s;
        for (int j=0; j<degree; ++j) {
            u += step;
            if (u>=prime) u-=prime;
            Vector next = support[u];
            quot[j] = prefix ^= previous;
            mult[j] = previous^next;
            previous = next;
        }
        const Vector low[2] = {at_most_512(mult), at_most_512(quot)};
        for (int k=0; k<2; ++k) for (int lane=0; lane<4; ++lane) {
            Word mask = low[k][lane];
            if ((lane+1)*64>count) {
                int remaining = count-lane*64;
                mask &= remaining<=0 ? 0 : (Word(1)<<remaining)-1;
            }
            while (mask) {
                int i = 64*lane + __builtin_ctzll(mask);
                mask &= mask-1;
                const Bits adjusted = transform(roots[i],s,k==1);
                int w = weight(adjusted);
                if (w>threshold || transform(adjusted,s,k==0)!=roots[i])
                    throw std::runtime_error("scalar orbit check disagrees");
                if (k==1) {
                    ++out.low_quotients;
                    ++low_divisions[i];
                } else {
                    ++out.low_multiples;
                    int minimum = degree+1;
                    if (!control) {
                        for (int t=1; t<=degree; ++t)
                            minimum = std::min(minimum,weight(transform(adjusted,t,true)));
                        if (minimum<=256) ++out.low_secondary;
                    }
                    if (!control)
                        std::cout << "multiple " << first+i << ' ' << s << ' ' << w << ' ' << minimum << '\n';
                }
                if (k==1 && !control)
                    std::cout << "quotient " << first+i << ' ' << s << ' ' << w << '\n';
            }
        }
    }
    for (int i=0; i<count; ++i) {
        out.least = std::min(out.least,weight(roots[i]));
        out.most_low_divisors = std::max(out.most_low_divisors,low_divisions[i]);
    }
    out.rows += count;
}

void positive_control() {
    Bits one;
    one.fill(~Word(0));
    one.back() = (Word(1)<<(degree%64))-1;
    Bits v = one;
    // Ten consecutive binary digits have 1024 distinct signed sums and 512 pairs.
    for (int j=0; j<10; ++j) v=transform(v,representative[j],false);
    if (weight(v)!=512) throw std::runtime_error("wrong planted ten-digit weight");
    Bits roots[2] = {transform(v,representative[10],false), transform(v,representative[10],true)};
    if (weight(roots[0])!=1024) throw std::runtime_error("wrong planted eleven-digit weight");
    Summary expected, observed;
    for (int i=0; i<2; ++i) {
        int low_divisors=0;
        for (int s=1; s<=degree; ++s) {
            if (weight(transform(roots[i],s,false))<=512) ++expected.low_multiples;
            if (weight(transform(roots[i],s,true))<=512) {++expected.low_quotients; ++low_divisors;}
        }
        expected.most_low_divisors=std::max(expected.most_low_divisors,low_divisors);
    }
    survey(roots,2,0,observed,true);
    if (observed.low_multiples!=expected.low_multiples || observed.low_quotients!=expected.low_quotients ||
        observed.most_low_divisors!=expected.most_low_divisors || observed.most_low_divisors<11 ||
        observed.low_multiples<1) throw std::runtime_error("missing planted orbit");
    std::cout << "control " << observed.low_multiples << ' ' << observed.low_quotients << ' '
              << observed.most_low_divisors << '\n';
}
}

int main(int argc,char**argv) {
    setup();
    if (argc==2 && std::string(argv[1])=="--control") {positive_control(); return 0;}
    if (argc!=5) {std::cerr<<"usage: gauss-digits base|plus|invplus BATCH.bin FIRST_SUPPORT SUPPORT_COUNT\n";return 2;}
    const std::string chart=argv[1];
    if (chart!="base" && chart!="plus" && chart!="invplus") throw std::runtime_error("invalid chart");
    const long first = std::stol(argv[3]);
    const int count = std::stoi(argv[4]);
    std::ifstream file(argv[2],std::ios::binary);
    if (!file || first<0 || count<1) throw std::runtime_error("invalid batch");
    Summary out;
    std::array<Bits,lanes> roots;
    while (out.rows<2*count) {
        int n = std::min(lanes,2*count-out.rows);
        if (!file.read(reinterpret_cast<char*>(roots.data()),n*sizeof(Bits)))
            throw std::runtime_error("truncated coordinate data");
        for (int i=0;i<n;++i) if (roots[i].back()>>(degree%64))
            throw std::runtime_error("nonzero coordinate padding");
        if (chart=="plus") for (int i=0;i<n;++i) roots[i]=translate(roots[i]);
        if (chart=="invplus") for (int i=0;i<n;i+=2) invert_translations(roots[i],roots[i+1]);
        survey(roots.data(),n,2*first+out.rows,out);
    }
    if (file.peek()!=std::char_traits<char>::eof()) throw std::runtime_error("trailing coordinates");
    std::cout << "batch " << first << ' ' << count << ' ' << out.least << ' '
              << out.low_multiples << ' ' << out.low_quotients << ' '
              << out.most_low_divisors << ' ' << out.low_secondary << ' ' << out.longest << ' '
              << out.run_root << ' ' << out.run_s << '\n';
}
