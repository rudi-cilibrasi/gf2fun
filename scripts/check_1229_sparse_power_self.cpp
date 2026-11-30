// Compare each unordered pair of signed Frobenius classes of odd powers once.
#include "projected_power_traces_1229.hpp"
#include <algorithm>
#include <filesystem>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>

namespace {
using namespace projected_power_traces_1229;
namespace fs = std::filesystem;
constexpr size_t sparse_rows = 319583, block_rows = 2048, buckets = 65536;
using Word = uint64_t;
struct Key { uint32_t high, low, index; };
static_assert(sizeof(Key) == 12);

fs::path path(const fs::path& dir, int max, size_t first) {
    return dir / (std::to_string(max) + "-" + std::to_string(first) + ".sig");
}

void make_blocks(const std::vector<Record>& records, const fs::path& dir, int max, size_t width) {
    const size_t rows = records.size();
    fs::create_directories(dir);
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t first = 0; first < rows; first += block_rows) {
        const size_t count = std::min(rows-first, block_rows);
        const auto dest = path(dir,max,first);
        if (fs::exists(dest) && fs::file_size(dest) == count*width*sizeof(Word)) continue;
        std::vector<Word> data(count*width);
        for (size_t j = 0; j < count; ++j) {
            SignedTraces seq(polynomial(records[first+j]),max);
            for (size_t a = 0; a < width; ++a) data[j*width+a] = seq.signature(2*a+1);
        }
        const fs::path temp = dest.string()+".tmp";
        std::ofstream out(temp,std::ios::binary);
        out.write(reinterpret_cast<const char*>(data.data()), data.size()*sizeof(Word));
        out.close();
        if (!out) throw std::runtime_error("cannot write signature block");
        fs::rename(temp,dest);
        #pragma omp critical
        { std::cerr << "block " << first << ' ' << count << '\n'; }
    }
}

template<typename Action>
void read_blocks(const fs::path& dir, int max, size_t width, size_t rows, Action action) {
    for (size_t first = 0; first < rows; first += block_rows) {
        const auto count = width*std::min(rows-first,block_rows);
        std::vector<Word> data(count);
        std::ifstream in(path(dir,max,first), std::ios::binary);
        in.read(reinterpret_cast<char*>(data.data()), count*sizeof(Word));
        if (!in || in.peek() != std::char_traits<char>::eof()) throw std::runtime_error("bad block");
        for (size_t j = 0; j < count; ++j) action(data[j], uint32_t(first*width+j));
    }
}

void scan(const std::vector<Record>& records, const fs::path& dir, int max, size_t width) {
    const size_t rows = records.size();
    std::vector<size_t> offsets(buckets+1);
    read_blocks(dir,max,width,rows,[&](Word key,uint32_t){ ++offsets[1+(key>>48)]; });
    std::partial_sum(offsets.begin(),offsets.end(),offsets.begin());
    long candidates = 0;
    std::vector<std::pair<uint32_t,uint32_t>> hits;
    std::vector<size_t> cursor(offsets);
    const size_t capacity = rows == sparse_rows ? rows*width : 123000000;
    // Process consecutive signature buckets together. Only one group occupies RAM.
    for (size_t first = 0; first < buckets;) {
        const auto limit = offsets[first]+capacity;
        const auto outside = std::upper_bound(offsets.begin()+first+1,offsets.end(),limit);
        const size_t last = std::max(first+1,size_t(outside-offsets.begin()-1));
        std::vector<Key> data(offsets[last]-offsets[first]);
        read_blocks(dir,max,width,rows,[&](Word key,uint32_t index) {
            const size_t bucket = key>>48;
            if (bucket < first || bucket >= last) return;
            data[cursor[bucket]++ - offsets[first]] = {uint32_t(key>>32),uint32_t(key),index};
        });
        #pragma omp parallel for schedule(dynamic,64) reduction(+:candidates)
        for (size_t bucket = first; bucket < last; ++bucket) {
            auto begin = data.begin()+(offsets[bucket]-offsets[first]), end = data.begin()+(offsets[bucket+1]-offsets[first]);
            std::sort(begin,end,[](const Key& a,const Key& b) {
                return std::tie(a.high,a.low,a.index) < std::tie(b.high,b.low,b.index);
            });
            for (auto it = begin; it != end;) {
                auto next = it+1;
                while (next != end && next->high == it->high && next->low == it->low) ++next;
                for (auto left = it; left != next; ++left)
                    for (auto right = left+1; right != next; ++right) {
                        ++candidates;
                        uint32_t a = left->index, b = right->index;
                        if (signed_conjugate(polynomial(records[a/width]),2*(a%width)+1,
                                             polynomial(records[b/width]),2*(b%width)+1)) {
                            #pragma omp critical
                            hits.emplace_back(a,b);
                        }
                    }
                it = next;
            }
        }
        first = last;
    }
    std::sort(hits.begin(),hits.end());
    for (auto [a,b] : hits)
        std::cout << "hit " << a/width << ' ' << 2*(a%width)+1 << ' '
                  << b/width << ' ' << 2*(b%width)+1 << '\n';
    std::cout << "entries " << rows*width << " fingerprint pairs " << candidates
              << " field pairs " << hits.size() << '\n';
}
}

int main(int argc,char** argv) {
    const bool projective = argc == 5 && std::string(argv[4]) == "--three-charts";
    if (argc != 4 && !projective)
        throw std::invalid_argument("expected sparse.poly checkpoint-directory odd-bound [--three-charts]");
    const size_t rows = projective ? 3*sparse_rows : sparse_rows;
    const int max = std::stoi(argv[3]);
    if (max<7 || max>2047 || !(max&1)) throw std::invalid_argument("invalid power bound");
    const size_t width = (max+1)/2;
    const auto records = read_records(argv[1],rows);
    const GF2X f = polynomial(records.front());
    for (size_t i : {size_t(0),rows/2,rows-1}) verify_traces(polynomial(records[i]),max);
    const GF2XModulus field(f);
    const GF2X control = MinPolyMod(InvMod(PowerXMod(28,field),field),field);
    if (SignedTraces(control,1).signature(1) != SignedTraces(f,7).signature(7)
        || !signed_conjugate(control,1,f,7) || signed_conjugate(polynomial(records[1]),1,f,7))
        throw std::runtime_error("signed power controls failed");
    make_blocks(records,argv[2],max,width);
    scan(records,argv[2],max,width);
}
