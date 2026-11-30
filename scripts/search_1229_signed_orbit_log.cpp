// Recover a numerical logarithm modulo the 74-bit third prime for degree 1229.
// Build with c++ -O3 -march=native -fopenmp -std=c++17 SOURCE -lntl -o orbit-log.
// Arguments are TABLE_BITS BABIES GIANTS_PER_CHUNK CHUNKS [--control].
// Standard input is the binary field mask, projected base and target masks,
// and prime, all in decimal. The public Python driver constructs these inputs.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <omp.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
using namespace NTL;
using Word = std::uint64_t;
constexpr int degree = 1229, channels = 56, block_size = 1 << 16;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

GF2X read_polynomial() {
    ZZ mask;
    if (!(std::cin >> mask) || mask < 0) throw std::invalid_argument("invalid polynomial mask");
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

Word hash_key(Word key) {
    key ^= key >> 30;
    key *= UINT64_C(0xbf58476d1ce4e5b9);
    key ^= key >> 27;
    key *= UINT64_C(0x94d049bb133111eb);
    return key ^ (key >> 31);
}

// The first n traces determine the numerator of the ordinary generating function.
GF2X trace_numerator(const GF2X& start, const GF2X& step, const GF2X& denominator,
                     const GF2XModulus& field, const vec_GF2& trace) {
    GF2XTransMultiplier multiplier;
    build(multiplier, start, field);
    const auto functional = UpdateMap(trace, multiplier, field);
    const auto prefix = to_GF2X(ProjectPowers(functional, degree, step, field));
    return MulTrunc(prefix, denominator, degree);
}

// One channel is Tr(a h^i + a^-1 h^-i). The two sequences have reciprocal
// denominators. Store their sum as one rational generating function.
struct TraceChannel {
    GF2XModulus denominator;
    GF2X numerator, inverse_series, next_block;

    TraceChannel(const GF2X& start, const GF2X& inverse_start, const GF2X& step,
                 const GF2X& inverse_step, const GF2XModulus& field, const vec_GF2& trace) {
        const GF2X forward = reverse(IrredPolyMod(step, field), degree);
        const GF2X backward = reverse(forward, degree);
        require(deg(forward) == degree && forward != backward, "unexpected signed orbit");
        const auto first = trace_numerator(start, step, forward, field, trace);
        const auto second = trace_numerator(inverse_start, inverse_step, backward, field, trace);
        GF2X product = forward * backward;
        build(denominator, product);
        numerator = first * backward + second * forward;
        inverse_series = InvTrunc(product, block_size);
        next_block = InvMod(PowerXMod(block_size, denominator), product);
    }
};

std::vector<TraceChannel> make_channels(GF2X start, GF2X step, const GF2XModulus& field) {
    auto inverse_start = InvMod(start, field.val()), inverse_step = InvMod(step, field.val());
    const auto start_square = SqrMod(start, field), step_square = SqrMod(step, field);
    const auto inverse_start_square = SqrMod(inverse_start, field);
    const auto inverse_step_square = SqrMod(inverse_step, field);
    const auto trace = TraceVec(field.val());
    std::vector<TraceChannel> result;
    for (int c = 0; c < channels; ++c) {
        result.emplace_back(start, inverse_start, step, inverse_step, field, trace);
        start = MulMod(start, start_square, field);
        step = MulMod(step, step_square, field);
        inverse_start = MulMod(inverse_start, inverse_start_square, field);
        inverse_step = MulMod(inverse_step, inverse_step_square, field);
    }
    return result;
}

Word direct_key(const GF2X& value, const GF2XModulus& field) {
    GF2X positive = value, negative = InvMod(value, field.val());
    const GF2X forward = SqrMod(positive, field), backward = SqrMod(negative, field);
    Word key = 0;
    for (int c = 0; c < channels; ++c) {
        if (IsOne(TraceMod(positive + negative, field))) key |= Word(1) << c;
        positive = MulMod(positive, forward, field);
        negative = MulMod(negative, backward, field);
    }
    return key;
}

// Transpose 64 channels by 64 successive exponents into one key per exponent.
void transpose(std::array<Word,64>& words) {
    constexpr Word masks[] = {0x5555555555555555ULL, 0x3333333333333333ULL,
        0x0f0f0f0f0f0f0f0fULL, 0x00ff00ff00ff00ffULL, 0x0000ffff0000ffffULL,
        0x00000000ffffffffULL};
    for (int k = 0; k < 6; ++k) {
        int shift = 1 << k;
        for (int start = 0; start < 64; start += 2*shift) {
            for (int i = start; i < start + shift; ++i) {
                Word change = ((words[i] >> shift) ^ words[i+shift]) & masks[k];
                words[i] ^= change << shift;
                words[i+shift] ^= change;
            }
        }
    }
}

template<class Callback>
void visit(const std::vector<TraceChannel>& series, Word offset, Word count,
           const std::atomic<bool>& done, Callback callback) {
    const Word blocks = (count+block_size-1)/block_size;
    require(offset % block_size == 0, "unaligned trace block");
#pragma omp parallel
    {
        const Word lo = blocks*omp_get_thread_num()/omp_get_num_threads();
        const Word hi = blocks*(omp_get_thread_num()+1)/omp_get_num_threads();
        std::array<GF2X,channels> states, bits;
        for (int c = 0; c < channels; ++c) {
            const auto& r = series[c];
            auto skip = PowerMod(r.next_block, to_ZZ(long(offset/block_size+lo)), r.denominator);
            states[c] = MulMod(r.numerator, skip, r.denominator);
        }
        for (Word block = lo; block < hi && !done.load(std::memory_order_relaxed); ++block) {
            const int length = std::min<Word>(block_size, count-block*block_size);
            const int words = (length+63)/64;
            for (int c = 0; c < channels; ++c) {
                const auto& r = series[c];
                MulTrunc(bits[c], states[c], r.inverse_series, length);
                auto used = bits[c].xrep.length();
                bits[c].xrep.SetLength(words);
                if (used < words) std::fill(bits[c].xrep.elts()+used, bits[c].xrep.elts()+words, 0UL);
                states[c] = MulMod(states[c], r.next_block, r.denominator);
            }
            for (int w = 0; w < words; ++w) {
                std::array<Word,64> keys{};
                for (int c = 0; c < channels; ++c) keys[c] = bits[c].xrep[w];
                transpose(keys);
                for (int j = 0; j < 64 && 64*w+j < length; ++j)
                    callback(offset+block*block_size+64*w+j, keys[j]);
            }
        }
    }
}

void run(int table_bits, Word babies, Word chunk, int chunks, bool control) {
    const Word capacity = Word(1) << table_bits, mask = capacity-1;
    require(babies > 0 && babies < capacity && babies < 0xffffffffULL &&
            chunk > 0 && chunk % block_size == 0 && chunks > 0, "invalid search dimensions");
    const GF2X polynomial = read_polynomial(), base = read_polynomial();
    GF2X target = read_polynomial();
    ZZ prime;
    std::cin >> prime;
    GF2XModulus field(polynomial);
    require(deg(polynomial) == degree && base != 1 && PowerMod(base,prime,field) == 1 &&
            PowerMod(target,prime,field) == 1, "invalid projected group");
    const ZZ stride = conv<ZZ>("3811937475977907919997") % prime;
    const GF2X step = PowerMod(base, stride, field);
    if (control) {
        ZZ exponent = -(2*to_ZZ(long(babies/3))+1)*PowerMod(to_ZZ(2),to_ZZ(921),prime)
                      - to_ZZ(long(chunk/3))*stride;
        exponent %= prime;
        if (exponent < 0) exponent += prime;
        target = PowerMod(base, exponent, field);
    }

    // The high hash bits and a baby index share one word; the home slot
    // supplies the low bits. Recheck collisions and displaced entries exactly.
    std::unique_ptr<Word[]> table(new Word[capacity]());
    std::atomic<bool> done{false};
    auto baby_series = make_channels(base, SqrMod(base,field), field);
    visit(baby_series, 0, babies, done, [&](Word i, Word key) {
        if (i == 0 || i == babies/2 || i == babies-1)
            require(key == direct_key(PowerMod(base,long(2*i+1),field),field), "invalid baby key");
        Word hash = hash_key(key), slot = hash & mask, empty = 0;
        Word value = (hash & 0xffffffff00000000ULL) | (i+1);
        while (!__atomic_compare_exchange_n(&table[slot], &empty, value, false,
                                             __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            slot = (slot+1) & mask;
            empty = 0;
        }
    });
    std::cerr << "Indexed " << babies << " odd exponents.\n";
    auto giant_series = make_channels(target, step, field);
    for (int block = 0; block < chunks && !done; ++block) {
        Word offset = Word(block)*chunk;
        visit(giant_series, offset, chunk, done, [&](Word j, Word key) {
            if (j == offset || j == offset+chunk/2 || j == offset+chunk-1)
                require(key == direct_key(MulMod(target,PowerMod(step,to_ZZ(long(j)),field),field),field),
                        "invalid giant key");
            Word hash = hash_key(key), slot = hash & mask;
            for (Word value = table[slot]; value; slot = (slot+1)&mask, value = table[slot]) {
                if ((value^hash) >> 32) continue;
                Word i = std::uint32_t(value)-1;
                GF2X baby = PowerMod(base,long(2*i+1),field);
                const GF2X giant = MulMod(target,PowerMod(step,to_ZZ(long(j)),field),field);
                const GF2X inverse = InvMod(giant, polynomial);
                for (int rotation = 0; rotation < degree; ++rotation, baby = SqrMod(baby,field)) {
                    if (baby != giant && baby != inverse) continue;
                    int sign = baby == giant ? 1 : -1;
                    ZZ exponent = (sign*to_ZZ(long(2*i+1))*PowerMod(to_ZZ(2),to_ZZ(rotation),prime)
                                   - to_ZZ(long(j))*stride) % prime;
                    if (exponent < 0) exponent += prime;
                    require(PowerMod(base,exponent,field) == target, "incorrect recovered exponent");
                    if (!done.exchange(true)) {
#pragma omp critical
                        std::cout << "log " << exponent << " baby " << i << " giant " << j
                                  << " rotation " << rotation << " sign " << sign << std::endl;
                    }
                    return;
                }
            }
        });
        std::cerr << "Completed search chunk " << block << ".\n";
    }
    require(done, "no logarithm in the requested scan");
}
}

int main(int argc, char** argv) {
    try {
        bool control = argc == 6 && std::string(argv[5]) == "--control";
        if (argc != 5 && !control) throw std::invalid_argument("TABLE_BITS BABIES GIANTS_PER_CHUNK CHUNKS [--control]");
        int table_bits = std::stoi(argv[1]);
        require(15 <= table_bits && table_bits <= 32, "unsupported hash table size");
        run(table_bits, std::stoull(argv[2]), std::stoull(argv[3]), std::stoi(argv[4]), control);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
