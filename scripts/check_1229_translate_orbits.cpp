// Search for Frobenius conjugacies that express a translate as a power of a sparse root.
#include "power_traces_1229.hpp"
#include <NTL/GF2XFactoring.h>
#include <iostream>
#include <numeric>
#include <tuple>
#include <unordered_map>

namespace {
using namespace sparse_traces_1229;
using Powers = std::pair<int, int>;
constexpr int pure_bound = 1229, mixed_bound = 16;
constexpr std::array<int, 32> probes{
    1231,1025,1543,1193,987,1391,741,1737,1333,1641,1475,511,1711,1519,1213,1371,
    1677,1345,1297,1823,2031,871,1037,1771,1123,1613,1999,937,1089,1597,1181,1861};
constexpr std::array<int, 12> extra{1231,1951,3319,3893,5561,6173,7927,8819,9829,10193,11717,13159};

Word bit(const std::vector<Word>& words, int j) { return (words[j/64] >> (j%64)) & 1; }

// In characteristic two, Tr((1+r)^j) sums Tr(r^i) over the binary submasks i of j.
void translate(std::vector<Word>& words) {
    for (auto& x : words) {
        x ^= (x << 1) & 0xaaaaaaaaaaaaaaaaULL;
        x ^= (x << 2) & 0xccccccccccccccccULL;
        x ^= (x << 4) & 0xf0f0f0f0f0f0f0f0ULL;
        x ^= (x << 8) & 0xff00ff00ff00ff00ULL;
        x ^= (x << 16) & 0xffff0000ffff0000ULL;
        x ^= x << 32;
    }
    for (size_t stride = 1; stride < words.size(); stride *= 2)
        for (size_t block = 0; block < words.size(); block += 2*stride)
            for (size_t k = block; k < block+stride; ++k) words[k+stride] ^= words[k];
}

Word signature(const std::vector<Word>& words, int a) {
    Word key = 0;
    for (int i = 0; i < 48; ++i)
        key |= bit(words, (31+2*((37*i)%113))*a) << i;
    return key;
}

NTL::GF2X evaluate(Powers powers, const NTL::GF2XModulus& field) {
    NTL::GF2X x(1, 1);
    auto [a,b] = powers;
    auto u = NTL::PowerMod(a < 0 ? NTL::InvMod(x, field.f) : x, std::abs(a), field);
    return NTL::MulMod(u, NTL::PowerMod(x+1, b, field), field);
}

// Every remaining match is decided by enumerating the conjugates, including shift zero.
int frobenius_shift(NTL::GF2X u, const NTL::GF2X& v, const NTL::GF2XModulus& field) {
    for (int k = 0; k < degree; ++k) {
        if (u == v) return k;
        NTL::SqrMod(u, u, field);
    }
    return -1;
}

bool check_pair(Taps taps, Powers left, Powers right) {
    const NTL::GF2XModulus field(pentanomial(taps));
    int k = frobenius_shift(evaluate(left,field), evaluate(right,field), field);
    if (k < 0) return false;
    #pragma omp critical
    std::cout << taps[0] << ' ' << taps[1] << ' ' << taps[2] << ' ' << left.first << ' '
              << left.second << ' ' << right.first << ' ' << right.second << ' ' << k << '\n';
    return true;
}

Word translated_bit(Traces& traces, int j) {
    traces.extend(j);
    Word sum = 1;  // Tr(1) in odd degree
    for (int i = j; i; i = (i-1)&j) sum ^= traces.bit(i);
    return sum;
}

long long pure_search(const std::vector<Taps>& rows) {
    int length = 64;
    while (length <= 255*pure_bound) length *= 2;
    long long hits = 0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:hits)
    for (size_t i = 0; i < rows.size(); ++i) {
        auto t = rows[i];
        Traces forward(reciprocal(t)), backward(t);
        auto pos = forward.including_zero(length), neg = backward.including_zero(length);
        std::unordered_multimap<Word,int> powers;
        for (int a = 1; a <= pure_bound; a += 2) {
            powers.emplace(signature(pos,a), a);
            powers.emplace(signature(neg,a), -a);
        }
        for (int reverse = 0; reverse < 2; ++reverse) {
            auto& shifted = reverse ? neg : pos;
            auto& source = reverse ? backward : forward;
            translate(shifted);
            for (int b = 1; b <= pure_bound; b += 2) {
                auto [it,end] = powers.equal_range(signature(shifted,b));
                for (; it != end; ++it) {
                    int a = it->second;
                    if (std::gcd(std::abs(a),b) != 1) continue;
                    auto& base = a > 0 ? forward : backward;
                    bool match = std::all_of(extra.begin(),extra.end(),[&](int j) {
                        base.extend(std::abs(a)*j);
                        return base.bit(std::abs(a)*j) == translated_bit(source,b*j);
                    });
                    if (match) hits += check_pair(reverse ? reciprocal(t) : t, {reverse ? -a : a,0}, {0,b});
                }
            }
        }
    }
    return hits;
}

struct MixedFunction {
    Powers powers;
    std::array<std::vector<int>,probes.size()> indices;
};

std::vector<MixedFunction> functions() {
    std::vector<MixedFunction> result;
    for (int a = 0; a <= mixed_bound; ++a) for (int b = 0; b <= mixed_bound; ++b) {
        if ((a%2 == 0) && (b%2 == 0)) continue; // square of a smaller function
        MixedFunction entry{{a,b},{}};
        for (size_t j = 0; j < probes.size(); ++j) {
            int p = probes[j], m = b*p;
            for (int s = m; ; s = (s-1)&m) {
                entry.indices[j].push_back(a*p+s);
                if (s == 0) break;
            }
        }
        result.push_back(std::move(entry));
    }
    return result;
}

long long mixed_search(const std::vector<Taps>& rows) {
    const auto choices = functions();
    const int count = 2*int(rows.size());
    const int last = 2*mixed_bound*(*std::max_element(probes.begin(), probes.end()));
    long long hits = 0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:hits)
    for (int first = 0; first < count; first += 64) {
        const int lanes = std::min(64,count-first);
        const Word active = lanes == 64 ? ~Word(0) : (Word(1)<<lanes)-1;
        std::vector<Word> moments(last+1);
        moments[0] = active;
        for (int lane = 0; lane < lanes; ++lane) {
            int i = first+lane;
            Traces traces(i%2 ? rows[i/2] : reciprocal(rows[i/2]));
            traces.extend(last);
            for (int j = 1; j <= last; ++j) moments[j] |= traces.bit(j)<<lane;
        }
        // A bit lane represents one oriented polynomial. Each XOR tests all 64 at once.
        std::vector<std::array<Word,probes.size()>> signatures(choices.size());
        for (size_t k = 0; k < choices.size(); ++k)
            for (size_t j = 0; j < probes.size(); ++j)
                for (int index : choices[k].indices[j]) signatures[k][j] ^= moments[index];
        for (size_t k = 0; k < choices.size(); ++k) for (size_t l = 0; l < k; ++l) {
            Word possible = active;
            for (size_t j = 0; possible && j < probes.size(); ++j)
                possible &= ~(signatures[k][j]^signatures[l][j]);
            for (; possible; possible &= possible-1) {
                int i = first+__builtin_ctzll(possible);
                hits += check_pair(i%2 ? reciprocal(rows[i/2]) : rows[i/2], choices[k].powers, choices[l].powers);
            }
        }
    }
    return hits;
}

void controls(Taps taps) {
    Traces traces(reciprocal(taps));
    auto words = traces.including_zero(4096);
    translate(words);
    const NTL::GF2XModulus field(pentanomial(taps));
    for (int j : {0,1,63,64,255,1229,2031,4095}) {
        auto y = evaluate({0,j},field);
        if (bit(words,j) != NTL::IsOne(NTL::TraceMod(y,field.f)))
            throw std::logic_error("translated traces disagree with field traces");
    }
    auto u = evaluate({3,5},field), v = u;
    for (int i = 0; i < 37; ++i) NTL::SqrMod(v,v,field);
    if (frobenius_shift(u,v,field) != 37)
        throw std::logic_error("failed to recover the control conjugacy");
    for (auto [a,b] : {Powers{0,1}, Powers{1,0}, Powers{5,9}, Powers{15,16}}) {
        int j = 1391, m = b*j;
        traces.extend((a+b)*j);
        Word folded = 0;
        for (int k = m; ; k = (k-1)&m) {
            folded ^= (a*j+k ? traces.bit(a*j+k) : 1);
            if (k == 0) break;
        }
        if (folded != NTL::IsOne(NTL::TraceMod(evaluate({a*j,b*j},field),field.f)))
            throw std::logic_error("mixed trace disagrees with field evaluation");
    }
}
} // namespace

int main() {
    try {
        int count;
        if (!(std::cin >> count) || count != 319583) throw std::invalid_argument("expected the full support census");
        std::vector<Taps> rows(count);
        for (auto& t : rows)
            if (!(std::cin >> t[0] >> t[1] >> t[2]) || !(0<t[0] && t[0]<t[1] && t[1]<t[2] &&
                    t[2]<degree && t<reciprocal(t))) throw std::invalid_argument("invalid support");
        std::string extra_input;
        if (std::cin >> extra_input || !std::is_sorted(rows.begin(),rows.end()) ||
                std::adjacent_find(rows.begin(),rows.end()) != rows.end()) throw std::invalid_argument("unexpected census");
        controls(rows.front());
        controls(reciprocal(rows.back()));
        long long pure = pure_search(rows), mixed = mixed_search(rows);
        std::cerr << count*2 << " oriented pentanomials. Pure-power conjugacies: " << pure
                  << ". Mixed-power conjugacies: " << mixed << ".\n";
        return pure || mixed ? 1 : 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
