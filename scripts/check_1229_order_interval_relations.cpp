// Deterministic baby-step giant-step bound on a sparse root's projected order.
// The Python driver checks the field and the known part of the order.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
using Word = std::uint64_t;
using Bytes = std::vector<unsigned char>;
constexpr int degree = 1229;
constexpr int block_size = 1 << 17;
using TraceBlock = std::array<Bytes,8>;

Word mix(Word z) {
    z ^= z >> 30;
    z *= UINT64_C(0xbf58476d1ce4e5b9);
    z ^= z >> 27;
    z *= UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

Word bloom_bits(Word key) {
    Word h = mix(key + UINT64_C(0xf7df3b916249ba11)), bits = 0;
    for (int i = 0; i < 5; ++i) bits |= Word(1) << ((h >> (6*i)) & 63);
    return bits;
}

Word transpose(Word x) {
    // Transpose the eight-by-eight binary matrix contained in a word.
    Word t = (x ^ (x >> 7)) & UINT64_C(0x00aa00aa00aa00aa);
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & UINT64_C(0x0000cccc0000cccc);
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & UINT64_C(0x00000000f0f0f0f0);
    return x ^ t ^ (t << 28);
}

class TraceSequences {
    GF2X denominator, inverse;
    std::array<GF2X,8> numerators;
    std::vector<GF2X> shifts;
    Word count;

    void make_block(Word index, int length, const GF2XModulus& modulus, TraceBlock& bits) const {
        for (int i = 0; i < 8; ++i) {
            auto numerator = MulMod(numerators[i], shifts[index], modulus);
            auto coefficients = MulTrunc(numerator, inverse, length + 8);
            bits[i].resize((length + 15) / 8);
            BytesFromGF2X(bits[i].data(), coefficients, bits[i].size());
        }
    }

public:
    TraceSequences(const GF2XModulus& field, const GF2X& step, const GF2X& start,
                   const GF2X& scale, Word size) : count(size) {
        auto minimal = IrredPolyMod(step, field);
        if (deg(minimal) != degree) throw std::runtime_error("trace step has smaller degree");
        reverse(denominator, minimal, degree);
        inverse = InvTrunc(denominator, std::min<Word>(block_size,count) + 8);
        GF2XModulus modulus(denominator);
        auto trace = TraceVec(field.val());
        auto a = start;
        for (int i = 0; i < 8; ++i) {
            GF2XTransMultiplier multiplier;
            build(multiplier, a, field);
            auto linear = UpdateMap(trace, multiplier, field);
            auto prefix = to_GF2X(ProjectPowers(linear, degree, step, field));
            numerators[i] = MulTrunc(prefix, denominator, degree);
            a = MulMod(a, scale, field);
        }
        auto shift = InvMod(PowerXMod(block_size, modulus), denominator);
        for (Word i = 0; i < count; i += block_size)
            shifts.push_back(i ? MulMod(shifts.back(), shift, modulus) : GF2X(1));
    }

    Word key_at(Word i, bool transposed) const {
        GF2XModulus modulus(denominator);
        TraceBlock bits;
        int offset = i % block_size;
        make_block(i / block_size, offset + 1, modulus, bits);
        Word key = 0;
        for (int j = 0; j < 8; ++j) {
            int w = bits[j][offset/8] + 256*bits[j][offset/8 + 1];
            key |= Word((w >> (offset % 8)) & 255) << (8*j);
        }
        return transposed ? transpose(key) : key;
    }

    template<class Callback>
    void visit(bool transposed, Callback callback, bool parallel = true) const {
#pragma omp parallel if(parallel)
        {
            GF2XModulus modulus(denominator);
            TraceBlock bits;
#pragma omp for schedule(dynamic,4)
            for (Word block = 0; block < shifts.size(); ++block) {
                int length = std::min<Word>(block_size, count - block*block_size);
                make_block(block, length, modulus, bits);
                for (int i = 0; i < length; i += 8) {
                    std::array<Word,8> keys{};
                    for (int k = 0; k < 8; ++k) {
                        int w = bits[k][i/8] + 256*bits[k][i/8 + 1];
                        for (int j = 0; j < 8; ++j)
                            keys[j] |= Word((w >> j) & 255) << (8*k);
                    }
                    for (int j = 0; j < std::min(8,length-i); ++j)
                        callback(block*block_size+i+j, transposed ? transpose(keys[j]) : keys[j]);
                }
            }
        }
    }
};

Word direct_key(GF2X z, const GF2X& g, const GF2X& h, const GF2XModulus& field) {
    Word key = 0;
    for (int j = 0; j < 8; ++j) {
        auto a = z;
        for (int i = 0; i < 8; ++i) {
            if (IsOne(TraceMod(a,field))) key |= Word(1) << (8*j+i);
            a = MulMod(a,g,field);
        }
        z = MulMod(z,h,field);
    }
    return key;
}

void check_samples(const TraceSequences& streams, Word size, const GF2X& start, const GF2X& step,
                   bool transposed, const GF2X& g, const GF2X& h, const GF2XModulus& field) {
    const std::array<Word,6> positions{0, size/3, size/2, size-1,
        std::min<Word>(block_size-1,size-1), std::min<Word>(block_size,size-1)};
    for (Word i : positions) {
        auto z = MulMod(start,PowerMod(step,to_ZZ(i),field),field);
        if (streams.key_at(i,transposed) != direct_key(z,g,h,field))
            throw std::runtime_error("trace series and direct field traces disagree");
    }
}

struct FieldGrid {
    GF2X step, row_step, start;
    Word width, rows;
    bool transpose_keys;

    GF2X at(Word row, Word column, const GF2XModulus& field) const {
        return MulMod(start, MulMod(PowerMod(step,to_ZZ(column),field),
                                    PowerMod(row_step,to_ZZ(row),field),field),field);
    }

    template<class Callback>
    void visit(const GF2XModulus& field, const GF2X& scale, Callback callback) const {
        std::vector<GF2X> starts(rows);
        starts[0] = start;
        for (Word row = 1; row < rows; ++row) starts[row] = MulMod(starts[row-1],row_step,field);
#pragma omp parallel for schedule(dynamic)
        for (Word row = 0; row < rows; ++row) {
            TraceSequences sequence(field,step,starts[row],scale,width);
            sequence.visit(transpose_keys,[&](Word column, Word key) {callback(row,column,key);},false);
        }
    }
};

int compare_grids(const GF2XModulus& field, const FieldGrid& left, const FieldGrid& right) {
    // The two keys sample the same 8 by 8 matrix of absolute traces.
    // Sorting both lists retains every collision and its multiplicity.
    auto keys = [&](const FieldGrid& grid, const FieldGrid& other) {
        std::vector<Word> result(grid.width*grid.rows);
        grid.visit(field,other.step,[&](Word row, Word col, Word key) {
            result[row*grid.width+col] = key;
        });
        for (Word i : {Word(0), static_cast<Word>(result.size()/2), static_cast<Word>(result.size()-1)}) {
            auto value = grid.at(i/grid.width, i%grid.width, field);
            if (result[i] != direct_key(value,left.step,right.step,field))
                throw std::runtime_error("grid key disagrees with the field element");
        }
        std::sort(result.begin(), result.end());
        return result;
    };
    auto a = keys(left,right), b = keys(right,left);
    std::vector<Word> common;
    auto i = a.begin(), j = b.begin();
    while (i != a.end() && j != b.end()) {
        if (*i < *j) ++i;
        else if (*j < *i) ++j;
        else {
            Word key = *i;
            common.push_back(key);
            do { ++i; } while (i != a.end() && *i == key);
            do { ++j; } while (j != b.end() && *j == key);
        }
    }
    std::cout << a.size() << " left points, " << b.size() << " right points, "
              << common.size() << " distinct shared keys.\n";
    if (common.empty()) return 0;
    auto positions = [&](const FieldGrid& grid, const FieldGrid& other) {
        std::vector<std::array<Word,3>> found;
        grid.visit(field,other.step,[&](Word row, Word col, Word key) {
            if (std::binary_search(common.begin(),common.end(),key)) {
#pragma omp critical
                found.push_back({key,row,col});
            }
        });
        std::sort(found.begin(),found.end());
        return found;
    };
    auto lhs = positions(left,right), rhs = positions(right,left);
    for (auto u : lhs) {
        auto v = std::lower_bound(rhs.begin(),rhs.end(),std::array<Word,3>{u[0],0,0});
        for (; v != rhs.end() && (*v)[0] == u[0]; ++v)
            if (left.at(u[1],u[2],field) == right.at((*v)[1],(*v)[2],field))
                std::cout << "grid match " << u[1] << " " << u[2] << " " << (*v)[1] << " " << (*v)[2] << "\n";
    }
    return 0;
}

struct OrbitJob {
    ZZ u, v, w, z;
    long i_limit, j_limit;
};

int compare_orientations(const GF2XModulus& field, const GF2X& x, const GF2X& y,
                         const std::vector<OrbitJob>& jobs) {
    std::vector<GF2X> roots(degree);
    roots[0] = y;
    for (int t = 1; t < degree; ++t) roots[t] = SqrMod(roots[t-1],field);
    if (SqrMod(roots.back(),field) != y) return 2;
    std::vector<std::vector<std::array<long,2>>> matches(degree);
    std::vector<Word> cardinalities(degree);
#pragma omp parallel for schedule(dynamic,1)
    for (int t = 0; t < degree; ++t) {
        const auto& job = jobs[t];
        auto quotient = [&](const ZZ& u, const ZZ& v) {
            return MulMod(PowerMod(x,u,field), PowerMod(roots[t],-v,field), field);
        };
        const auto a = quotient(job.u,job.v), b = quotient(-job.w,-job.z);
        if (IsOne(a) || IsOne(b)) {
            matches[t].push_back(IsOne(a) ? std::array<long,2>{1,0} : std::array<long,2>{0,1});
            continue;
        }
        const Word left = job.i_limit+1, right = 2*job.j_limit+1;
        Word buckets = 1;
        while (buckets < left) buckets <<= 1;
        std::vector<long> head(buckets,-1), next(left);
        std::vector<Word> keys(left);
        TraceSequences first(field,a,GF2X(1),b,left);
        first.visit(false,[&](Word i, Word key) {
            auto k = mix(key) & (buckets-1);
            keys[i] = key; next[i] = head[k]; head[k] = i;
        },false);
        auto start = PowerMod(b,to_ZZ(-job.j_limit),field);
        TraceSequences second(field,b,start,a,right);
        second.visit(true,[&](Word offset, Word key) {
            auto j = static_cast<long>(offset)-job.j_limit;
            for (long i = head[mix(key) & (buckets-1)]; i != -1; i = next[i]) {
                if (keys[i] == key && PowerMod(a,to_ZZ(i),field) == PowerMod(b,to_ZZ(j),field))
                    matches[t].push_back({i,j});
            }
        },false);
        cardinalities[t] = left+right;
    }
    Word steps = 0;
    for (int t = 0; t < degree; ++t) {
        steps += cardinalities[t];
        if (matches[t] != std::vector<std::array<long,2>>{{0,0}}) {
            std::cout << "orientation " << t << " matched";
            for (auto pair : matches[t]) std::cout << " (" << pair[0] << "," << pair[1] << ")";
            std::cout << "\n";
            return 1;
        }
    }
    std::cout << degree << " orientations, " << steps << " progression points, only zero relations.\n";
    return 0;
}

struct Candidate { Word key, giant; };

int run(Word capacity, Word giants, bool control, bool wheel, const GF2XModulus& field, const ZZ& known,
        const GF2X* base = nullptr, const GF2X* target = nullptr, const GF2X* giant_step = nullptr) {
    // All prime factors of 2^1229-1 are ±1 mod 8. Every possible order
    // 1+2458*i is coprime to the wheel primes and has the same restriction mod 8.
    constexpr Word period = 4*3*5*7*11*13*17;
    std::vector<unsigned char> allowed;
    Word babies = capacity;
    if (wheel) {
        allowed.assign(period,1);
        for (Word i = 0; i < period; ++i) {
            Word t = 1 + 2458*i;
            if (t % 8 != 1 && t % 8 != 7) allowed[i] = 0;
            for (int p : {3,5,7,11,13,17}) if (t % p == 0) allowed[i] = 0;
        }
        Word residues = std::count(allowed.begin(),allowed.end(),1);
        if (residues != 184320 || capacity < residues)
            throw std::invalid_argument("incorrect wheel size or a baby table too small for its period");
        babies = period*(capacity/residues);
    }
    Word planted = babies/3;
    if (wheel) while (!allowed[planted % period]) ++planted;
    auto s = PowerXMod(known,field);
    auto g = base ? *base : PowerMod(s,2458,field);
    auto h = giant_step ? *giant_step : InvMod(PowerMod(g,to_ZZ(babies),field),field.val());
    auto wanted = control ? PowerMod(g,to_ZZ(babies)*(giants/2) + planted,field)
                          : InvMod(s,field.val());
    ZZ midpoint = to_ZZ(babies) * giants / 2;
    if (giant_step) wanted = *target;
    else if (target && !control)
        wanted = MulMod(*target, PowerMod(g, midpoint, field), field);
    TraceSequences small(field,g,GF2X(1),h,babies), large(field,h,wanted,g,giants);
    check_samples(small,babies,GF2X(1),g,false,g,h,field);
    check_samples(large,giants,wanted,h,true,g,h,field);
    auto filter = std::make_unique<Word[]>(capacity);
    small.visit(false,[&](Word i, Word key) {
        if (wheel && !allowed[i % period]) return;
        __atomic_fetch_or(&filter[mix(key) & (capacity-1)], bloom_bits(key), __ATOMIC_RELAXED);
    });

    std::vector<std::vector<Candidate>> passed(omp_get_max_threads());
    large.visit(true,[&](Word j, Word key) {
        auto bits = bloom_bits(key);
        if ((filter[mix(key) & (capacity-1)] & bits) == bits)
            passed[omp_get_thread_num()].push_back({key,j});
    });
    filter.reset();
    Word buckets = std::max<Word>(4096,capacity >> 8);
    std::vector<int> heads(buckets,-1), next;
    std::vector<Candidate> candidates;
    for (const auto& thread : passed) {
        for (auto c : thread) {
            if (candidates.size() >= static_cast<size_t>(std::numeric_limits<int>::max()))
                throw std::overflow_error("too many candidates for an integer index");
            Word slot = mix(c.key) & (buckets-1);
            next.push_back(heads[slot]);
            heads[slot] = static_cast<int>(candidates.size());
            candidates.push_back(c);
        }
    }
    std::vector<std::array<Word,2>> exact;
    Word fingerprint_matches = 0;
    small.visit(false,[&](Word i, Word key) {
        if (wheel && !allowed[i % period]) return;
        for (int p = heads[mix(key) & (buckets-1)]; p != -1; p = next[p]) {
            if (candidates[p].key != key) continue;
            Word j = candidates[p].giant;
#pragma omp critical
            {
                ++fingerprint_matches;
                if (PowerMod(g,to_ZZ(i),field) == MulMod(wanted,PowerMod(h,to_ZZ(j),field),field))
                    exact.push_back({i,j});
            }
        }
    });
    std::cout << babies << " baby interval, " << (wheel ? babies/period*184320 : babies) << " retained baby steps, " << giants << " giant steps, " << candidates.size()
              << " Bloom positives, " << fingerprint_matches << " equal fingerprints, "
              << exact.size() << " field matches.\n";
    if (giant_step) {
        std::sort(exact.begin(), exact.end());
        for (auto pair : exact) std::cout << "rectangle match " << pair[0] << " " << pair[1] << "\n";
    } else if (target && !control) {
        for (auto pair : exact)
            std::cout << "centered logarithm " << to_ZZ(babies)*pair[1]+pair[0]-midpoint << "\n";
    }
    if (control) return exact != std::vector<std::array<Word,2>>{{planted,giants/2}};
    return target ? 0 : !exact.empty();
}
}

int main(int argc, char** argv) {
    auto decode = [](const ZZ& value) {
        GF2X result;
        for (long i = 0; i < NumBits(value); ++i)
            if (bit(value, i)) SetCoeff(result, i);
        return result;
    };
    if (argc == 2 && std::string(argv[1]) == "orientations") {
        ZZ f, a, b;
        if (!(std::cin >> f >> a >> b) || f <= 0 || a <= 1 || b <= 1 ||
            NumBits(a) > degree || NumBits(b) > degree) return 2;
        GF2X modulus = decode(f);
        if (deg(modulus) != degree || !IterIrredTest(modulus)) return 2;
        std::vector<OrbitJob> jobs(degree);
        for (auto& j : jobs)
            if (!(std::cin >> j.u >> j.v >> j.w >> j.z >> j.i_limit >> j.j_limit)
                    || j.i_limit < 0 || j.j_limit < 0) return 2;
        return compare_orientations(GF2XModulus(modulus),decode(a),decode(b),jobs);
    }
    if (argc == 2 && std::string(argv[1]) == "grid") {
        ZZ field_mask, step, row_step, start;
        if (!(std::cin >> field_mask) || field_mask <= 0) return 2;
        GF2X f = decode(field_mask);
        if (deg(f) != degree || !IterIrredTest(f)) return 2;
        std::array<FieldGrid,2> grids;
        for (int k = 0; k < 2; ++k) {
            Word width, rows;
            if (!(std::cin >> step >> row_step >> start >> width >> rows) ||
                step <= 1 || row_step <= 0 || start <= 0 || NumBits(step) > degree ||
                NumBits(row_step) > degree || NumBits(start) > degree || !width || !rows ||
                rows > (Word(1)<<31)/width) return 2;
            grids[k] = {decode(step),decode(row_step),decode(start),width,rows,k != 0};
        }
        return compare_grids(GF2XModulus(f),grids[0],grids[1]);
    }
    if (argc != 4) return 2;
    int b = std::stoi(argv[1]), j = std::stoi(argv[2]);
    if (b < 10 || b > 31 || j < 10 || j > 44) return 2;
    const std::string mode = argv[3];
    // In wheel-rectangle the caller supplies the shifted target and stride.
    // Only use it when the allowed baby residues are valid for every row.
    const bool rectangle = mode == "rectangle" || mode == "wheel-rectangle";
    if (mode == "log" || rectangle) {
        ZZ modulus_mask, base_mask, target_mask;
        if (!(std::cin >> modulus_mask >> base_mask >> target_mask)) return 2;
        GF2X modulus = decode(modulus_mask), base = decode(base_mask), target = decode(target_mask);
        if (deg(modulus) != degree || !IterIrredTest(modulus) || deg(base) < 1 || deg(base) >= degree
                || deg(target) < (rectangle ? 0 : 1) || deg(target) >= degree) return 2;
        if (rectangle) {
            ZZ stride_mask;
            if (!(std::cin >> stride_mask)) return 2;
            auto stride = decode(stride_mask);
            if (deg(stride) < 1 || deg(stride) >= degree) return 2;
            return run(Word(1)<<b,Word(1)<<j,false,mode == "wheel-rectangle",GF2XModulus(modulus),
                       ZZ(1),&base,&target,&stride);
        }
        return run(Word(1)<<b,Word(1)<<j,false,false,GF2XModulus(modulus),
                   ZZ(1),&base,&target);
    }
    ZZ known;
    GF2X sparse;
    SetCoeff(sparse,0); SetCoeff(sparse,degree);
    if (!(std::cin >> known) || known <= 0) return 2;
    for (int i = 0; i < 3; ++i) {
        int tap;
        if (!(std::cin >> tap) || tap <= 0 || tap >= degree) return 2;
        SetCoeff(sparse,tap);
    }
    if (!IterIrredTest(sparse)) return 2;
    if (mode != "control" && mode != "actual" && mode != "wheel" && mode != "wheel-control") return 2;
    return run(Word(1)<<b,Word(1)<<j,mode=="control" || mode=="wheel-control",
               mode=="wheel" || mode=="wheel-control",GF2XModulus(sparse),known);
}
