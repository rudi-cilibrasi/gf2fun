// Enumerate codelength-bounded rational approximants for every sparse conjugate.
// The coordinate vectors and field conventions come from check_1229_common_roots.cpp.
#define main common_roots_main
#include "check_1229_common_roots.cpp"
#undef main

#include <omp.h>
#include <utility>

using Word = std::uint64_t;
constexpr long max_denominator_degree = 20;
constexpr long score_threshold = 22;

long leading_zeros(Word value) {
    return value ? __builtin_clzll(value) : 64;
}

// Minimize the degree of S*B modulo T^64 with 0 <= deg B <= 20.
// The first cancellation is against T^64, whose top bit disappears.
std::pair<Word, Word> best_approximant(Word series) {
    if (leading_zeros(series) >= max_denominator_degree) return {1, series};
    long gap = leading_zeros(series)+1;
    Word upper = series << gap, lower = series;
    Word upper_den = Word(1) << gap, lower_den = 1;
    for (;;) {
        if (upper < lower) {
            std::swap(upper, lower);
            std::swap(upper_den, lower_den);
        }
        if (leading_zeros(lower) >= max_denominator_degree) return {lower_den, lower};
        gap = leading_zeros(lower)-leading_zeros(upper);
        upper ^= lower << gap;
        upper_den ^= lower_den << gap;
    }
}

// After transposition, entry 63-j contains series coefficients for shift j
// in decreasing bit positions, as required by best_approximant().
void transpose(Word* rows) {
    Word mask = 0xffffffffULL;
    for (long step=32; step; step >>= 1, mask ^= mask << step) {
        for (long i=0; i<64; i=(i+step+1)&~step) {
            Word exchange = (rows[i] ^ (rows[i+step] >> step)) & mask;
            rows[i] ^= exchange;
            rows[i+step] ^= exchange << step;
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    ZZ field_mask, period_mask;
    if (!(std::cin >> field_mask >> period_mask)) return 2;
    GF2XModulus field(polynomial(field_mask));
    std::vector<GF2X> basis{polynomial(period_mask)};
    while (basis.size() < degree) basis.push_back(SqrMod(basis.back(),field));
    std::array<GF2X,64> sequences;
    for (long i=0; i<degree; ++i) {
        GF2X r=basis[i];
        for (long n=0; n<64; ++n) {
            if (IsOne(coeff(r,degree-1))) SetCoeff(sequences[n],i);
            MulByXMod(r,r,field);
        }
    }
    std::ifstream input(argv[1], std::ios::binary | std::ios::ate);
    const long size = input.tellg();
    if (size != 639166L * bytes) throw std::runtime_error("incorrect coordinate census length");
    std::vector<Record> records(size / bytes);
    input.seekg(0);
    if (!input.read(reinterpret_cast<char*>(records.data()),size)) return 1;
    const GF2X cyclic=GF2X(degree,1)+1;
    #pragma omp parallel for schedule(dynamic, 16)
    for (long i=0; i<static_cast<long>(records.size()); ++i) {
        GF2X value=GF2XFromBytes(records[i].data(),bytes);
        if (deg(value)>=degree) throw std::runtime_error("nonzero coordinate padding");
        GF2X reversed=reverse(value,degree)%cyclic;
        Word chunks[20][64]={};
        for (long n=0; n<64; ++n) {
            auto convolution=sequences[n]*reversed;
            auto folded=trunc(convolution,degree)+(convolution>>degree);
            for (long j=0; j<folded.xrep.length(); ++j) chunks[j][n]=folded.xrep[j];
        }
        for (long c=0; c<20; ++c) {
            transpose(chunks[c]);
            for (long j=0; j<64 && 64*c+j<degree; ++j) {
                auto series=chunks[c][63-j];
                auto [b,rem]=best_approximant(series);
                long b_degree=63-leading_zeros(b), zeros=leading_zeros(rem);
                if (zeros < b_degree+score_threshold) continue;
                auto root=decode(records[i],basis);
                for (long t=0; t<64*c+j; ++t) SqrMod(root,root,field);
                auto v=root;
                Word exact=0;
                for (long n=0; n<64; ++n) {
                    exact=(exact<<1)+IsOne(coeff(v,degree-1));
                    MulByXMod(v,v,field);
                }
                GF2X denominator=polynomial(to_ZZ(b));
                auto numerator=MulMod(root,denominator,field);
                if (series!=exact || deg(GCD(numerator,denominator))>0 ||
                    degree-1-deg(numerator) < std::min(zeros,64-b_degree))
                    throw std::logic_error("incorrect rational approximant or Laurent data");
                #pragma omp critical
                std::cout << i << ' ' << 64*c+j << ' ' << b << ' ' << deg(numerator) << '\n';
            }
        }
    }
}
