// Exclude orders on the progression 1+2458u using signed binary rotations modulo 2^b-1.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace NTL;
using Word = std::uint64_t;
constexpr int n = 1229, width = 64, first_trace = 1949;

GF2X polynomial(const ZZ &integer) {
    if (integer <= 0)
        throw std::invalid_argument("invalid field mask");
    std::vector<unsigned char> bytes(NumBytes(integer));
    BytesFromZZ(bytes.data(), integer, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

// Each byte initially contains eight adjacent exponents at one trace index.
// The output bytes contain eight adjacent trace indices at one exponent.
Word transpose(Word x) {
    Word t = (x ^ (x >> 7)) & UINT64_C(0x00aa00aa00aa00aa);
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & UINT64_C(0x0000cccc0000cccc);
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & UINT64_C(0x00000000f0f0f0f0);
    return x ^ t ^ (t << 28);
}

Word direct_key(const GF2X &element, const GF2XModulus &field) {
    const GF2X inverse = InvMod(element, field.val());
    GF2X a = PowerMod(element, first_trace, field), b = PowerMod(inverse, first_trace, field);
    const GF2X da = SqrMod(element, field), db = SqrMod(inverse, field);
    Word key = 0;
    for (int i = 0; i < width; ++i) {
        if (IsOne(TraceMod(a + b, field)))
            key |= Word(1) << i;
        MulMod(a, a, da, field);
        MulMod(b, b, db, field);
    }
    return key;
}

constexpr long bits_per_block = 1 << 17;
struct Plane {
    GF2X d, top;
};
// For odd exponents the bilateral trace series is E*O/D, with D=E^2+T*O^2.
Plane baby(const GF2X &step, const GF2XModulus &field) {
    GF2X f = IrredPolyMod(step, field);
    if (deg(f) != n)
        throw std::runtime_error("bad baby degree");
    GF2X d = f * reverse(f, n), e, o;
    for (int i = 0; i <= deg(d); i++)
        if (IsOne(coeff(d, i)))
            SetCoeff(i % 2 ? o : e, i / 2);
    return {d, e * o};
}
// The first n trace values times the recurrence denominator determine the numerator.
GF2X numerator(const GF2X &start, const GF2X &step, const GF2XModulus &field, const GF2X &d) {
    GF2XTransMultiplier m;
    build(m, start, field);
    auto v = UpdateMap(TraceVec(field.val()), m, field);
    auto prefix = to_GF2X(ProjectPowers(v, n, step, field));
    return MulTrunc(prefix, d, n);
}
// Bilateral giant values need two initial values as well as two reciprocal steps.
Plane giant(const GF2X &start, const GF2X &step, const GF2XModulus &field) {
    auto f = IrredPolyMod(step, field), d = reverse(f, n);
    if (deg(f) != n)
        throw std::runtime_error("bad giant degree");
    return {f * d,
            numerator(start, step, field, d) * f +
                numerator(InvMod(start, field.val()), InvMod(step, field.val()), field, f) * d};
}
// Shifting the series by k coefficients multiplies its numerator by T^(-k) modulo D.
struct Series {
    GF2XModulus d;
    GF2X num, inv, shift;
    void init(const Plane &p) {
        d = GF2XModulus(p.d);
        inv = InvTrunc(p.d, bits_per_block);
        shift = InvMod(PowerXMod(bits_per_block, d), p.d);
        num = p.top;
    }
    void generate(unsigned char *out, int length) {
        for (int j = 0; j < length; j += bits_per_block) {
            const int len = std::min<long>(bits_per_block, length - j);
            auto part = MulTrunc(num, inv, len);
            BytesFromGF2X(out + j / 8, part, (len + 7) / 8);
            MulMod(num, num, shift, d);
        }
    }
};

struct Radix {
    int b;
    Word L, limit, padding;
    Radix(int bits)
        : b(bits), L((Word(1) << bits) - 1), limit(L / 3), padding(Word(1) << ((bits + 1) / 2)) {}
    Word rot(Word x, int k) const { return ((x << k) & L) | (x >> (b - k)); }
    Word abs(Word x) const { return std::min(x, L - x); }
    bool minimal(Word i) const {
        Word x = i;
        for (int k = 1; k < b; k++) {
            x = rot(x, 1);
            if (abs(x) < i)
                return false;
        }
        return true;
    }
    Word second(Word i) const {
        Word x = rot(i, b / 2);
        return std::min(abs(x), abs(rot(x, 1)));
    }
};
struct Receipts {
    // selected indexes the candidate odd exponents. The open-addressed table retains duplicate
    // keys.
    std::vector<Word> selected, key;
    std::vector<uint32_t> exponent;
    Word reps = 0, anchors = 0, mask = 0;
    Receipts(const Radix &R) {
        selected.resize((R.limit / 2 + 64) / 64);
        Word counted = 0;
#pragma omp parallel for schedule(static) reduction(+ : counted)
        for (Word i = 1; i <= R.limit; i += 2)
            if (R.minimal(i)) {
                counted++;
                Word a = R.second(i);
                a >>= __builtin_ctzll(a);
                for (Word e : {i, a}) {
                    Word w = e >> 1;
                    __atomic_fetch_or(&selected[w >> 6], Word(1) << (w & 63), __ATOMIC_RELAXED);
                }
            }
        reps = counted;
        for (auto s : selected)
            anchors += __builtin_popcountll(s);
        Word cap = 1;
        while (100 * cap < 155 * (anchors + 1))
            cap *= 2;
        mask = cap - 1;
        key.resize(cap);
        exponent.resize(cap);
        std::cout << "necklaces " << reps << " anchors " << anchors << " capacity " << cap
                  << std::endl;
        insert(0, 0);
    }
    bool has_exponent(Word j) const { return (selected[j >> 6] >> (j & 63)) & 1; }
    Word slot(Word h) const {
        h ^= h >> 32;
        h *= 0xd6e8feb86659fd93ULL;
        h ^= h >> 31;
        return h & mask;
    }
    void insert(Word h, Word e) {
        Word k = slot(h);
        while (exponent[k])
            k = (k + 1) & mask;
        key[k] = h;
        exponent[k] = e + 1;
    }
};
int main(int argc, char **argv) {
    if (argc != 4 || (std::string(argv[3]) != "scan" && std::string(argv[3]) != "control"))
        return 1;
    int b = std::stoi(argv[1]), jb = std::stoi(argv[2]);
    bool plant = std::string(argv[3]) == "control";
    if (b < 8 || b > 33 || jb < 12 || jb > 35)
        throw std::runtime_error("bad ranges");
    Radix R(b);
    Word J = Word(1) << jb, chunk = 1 << 20;
    ZZ fmask, ord;
    if (!(std::cin >> fmask >> ord))
        throw std::runtime_error("missing modulus or known factor");
    GF2XModulus field(polynomial(fmask));
    auto s = PowerXMod(ord, field), g = PowerMod(s, 2458, field),
         base = InvMod(PowerMod(g, to_ZZ(R.L), field), field.val());
    // The first giant has signed index -padding, so it is s^(-1)*g^(L*padding).
    auto h = MulMod(InvMod(s, field.val()), PowerMod(g, to_ZZ(R.L) * R.padding, field), field);
    // Plant an inverted, nontrivial Frobenius rotation at an interior giant index.
    Word plant_exp = 0, plant_giant = 0;
    int plant_shift = 0;
    if (plant) {
        Word u = R.L * (J / 2) + R.L / 3 + 17;
        Word residue = u % R.L, first = R.L;
        for (int k = 0; k < b; k++)
            first = std::min(first, R.abs(R.rot(residue, k)));
        Word raw_second = R.second(first), odd = raw_second >> __builtin_ctzll(raw_second);
        plant_exp = odd;
        plant_shift = R.b / 2 - 1;
        plant_giant = J / 2 + R.padding + 7;
        h = PowerMod(g, power2_ZZ(plant_shift) * plant_exp, field);
        h = InvMod(h, field.val());
        h = MulMod(h, InvMod(PowerMod(base, to_ZZ(plant_giant), field), field.val()), field);
    }
    Receipts cache(R);
    Word inserted = 0, collisions = 0, matches = 0, planted_matches = 0;
    for (int side = 0; side < 2; side++) {
        const Word logical = side == 0 ? (R.limit + 1) / 2 : J + 2 * R.padding + 1;
        const Word total = (logical + bits_per_block - 1) / bits_per_block * bits_per_block;
        std::array<Series, 64> seq;
#pragma omp parallel for schedule(dynamic)
        for (int k = 0; k < 64; k++) {
            int a = first_trace + 2 * k;
            auto P = side == 0 ? baby(PowerMod(g, a, field), field)
                               : giant(PowerMod(h, a, field), PowerMod(base, a, field), field);
            seq[k].init(P);
        }
        std::array<std::vector<unsigned char>, 64> planes;
        for (auto &x : planes)
            x.resize(chunk / 8);
        std::vector<Word> data(chunk);
        for (Word start = 0; start < total; start += chunk) {
            int take = std::min(chunk, total - start);
#pragma omp parallel for schedule(static)
            for (int k = 0; k < 64; k++)
                seq[k].generate(planes[k].data(), take);
#pragma omp parallel for schedule(static)
            for (int i = 0; i < take; i += 8) {
                Word out[8]{};
                for (int k = 0; k < 64; k += 8) {
                    Word w = 0;
                    for (int l = 0; l < 8; l++)
                        w |= Word(planes[k + l][i / 8]) << (8 * l);
                    w = transpose(w);
                    for (int l = 0; l < 8; l++)
                        out[l] |= ((w >> (8 * l)) & 255) << k;
                }
                std::copy(out, out + 8, data.begin() + i);
            }
            if (start == 0 || start + take >= logical || !(start % ((Word)1 << 28))) {
                int last = std::min<Word>(take, logical - start) - 1;
                for (int i : {0, std::min(last, 137), std::min(last, 3919), last}) {
                    Word j = start + i;
                    auto z = side == 0 ? PowerMod(g, to_ZZ(2 * j + 1), field)
                                       : MulMod(h, PowerMod(base, to_ZZ(j), field), field);
                    if (data[i] != direct_key(z, field))
                        throw std::runtime_error("wrong trace tag");
                }
            }
            int used = std::min<Word>(take, logical - start);
            if (side == 0) {
                for (int i = 0; i < used; i++)
                    if (cache.has_exponent(start + i)) {
                        cache.insert(data[i], 2 * (start + i) + 1);
                        inserted++;
                    }
            } else {
#pragma omp parallel for schedule(static) reduction(+ : collisions, matches, planted_matches)
                for (int i = 0; i < used; i++) {
                    Word tag = data[i], ix = cache.slot(tag), idx = start + i;
                    while (cache.exponent[ix]) {
                        if (cache.key[ix] == tag) {
                            collisions++;
                            Word e = cache.exponent[ix] - 1;
                            auto wanted = MulMod(h, PowerMod(base, to_ZZ(idx), field), field),
                                 inv = InvMod(wanted, field.val()),
                                 v = PowerMod(g, to_ZZ(e), field);
                            for (int k = 0; k <= 2 * b; k++) {
                                int sg = v == wanted ? 1 : v == inv ? -1 : 0;
                                if (sg) {
                                    matches++;
#pragma omp critical
                                    std::cout << "field match " << e << " " << idx << " " << k
                                              << " " << sg << std::endl;
                                    if (plant && e == plant_exp && idx == plant_giant &&
                                        k == plant_shift && sg == -1)
                                        planted_matches++;
                                    break;
                                }
                                SqrMod(v, v, field);
                            }
                        }
                        ix = (ix + 1) & cache.mask;
                    }
                }
            }
            if (!((start + take) % ((Word)1 << 27)) || start + take == total)
                std::cout << (side ? "giant" : "baby") << " " << start + used << "/" << logical
                          << " " << inserted << " " << collisions << " " << matches << std::endl;
        }
    }
    if (inserted != cache.anchors || (plant ? planted_matches != 1 : matches != 0))
        throw std::runtime_error("coverage check");
}
