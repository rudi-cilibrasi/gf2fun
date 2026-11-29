// Build with C++17, -O3 -march=native -fopenmp, NTL and GMP.
// The Python checker authenticates the input from check_1229_common_roots.py.
#include <NTL/GF2X.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace NTL;
using Word = uint64_t;
constexpr unsigned n = 1229, max_gap = n/2, columns = max_gap+1;
constexpr size_t roots = 639166, genuine = roots*columns;
using Coordinates = std::array<Word,20>;

unsigned bit(const Coordinates &a, unsigned i) { return (a[i/64] >> (i%64)) & 1; }

GF2X cyclotomic() {
    GF2X f;
    for (unsigned i=0; i<n; ++i) SetCoeff(f,i);
    return f;
}

// Modulo Phi_n each residue has a unique even-weight n-bit representative.
// Multiplying by Z rotates that representative. The n-th power therefore
// identifies exactly the orbit of rotations of a nonzero residue.
Coordinates orbit_tag(const Coordinates &v, const GF2XModulus &field) {
    auto a = GF2XFromBytes(reinterpret_cast<const unsigned char *>(v.data()),sizeof(v));
    auto t = PowerMod(a % field.val(),n,field);
    if (IsZero(t)) throw std::runtime_error("sparse root lies in F2");
    if (weight(t)%2) t += field.val();
    Coordinates out{};
    BytesFromGF2X(reinterpret_cast<unsigned char *>(out.data()),t,sizeof(out));
    return out;
}

Coordinates planted(const Coordinates &v, unsigned gap, unsigned shift, bool add_one) {
    Coordinates out{};
    for (unsigned i=0; i<n; ++i) {
        unsigned b = bit(v,i) ^ add_one;
        if (gap) b ^= bit(v,(i+n-gap)%n);
        const unsigned j = (i+shift)%n;
        out[j/64] |= Word(b) << (j%64);
    }
    return out;
}

// Partition by high byte, then sort every bucket exactly. The additional three
// keys are independently generated from full normal-coordinate controls.
void check_distinct(const std::vector<Word> &keys, int workers) {
    std::vector<std::array<size_t,256>> offsets(workers);
#pragma omp parallel for
    for (int t=0; t<workers; ++t)
        for (size_t i=t*keys.size()/workers; i<(t+1)*keys.size()/workers; ++i)
            ++offsets[t][keys[i]>>56];

    std::array<size_t,257> starts{};
    for (unsigned b=0; b<256; ++b) {
        size_t next=starts[b];
        for (auto &part : offsets) {
            size_t count=part[b];
            part[b]=next;
            next+=count;
        }
        starts[b+1]=next;
    }
    if (starts.back()!=keys.size()) throw std::runtime_error("missing table entry");
    std::vector<Word> sorted(keys.size());
#pragma omp parallel for
    for (int t=0; t<workers; ++t)
        for (size_t i=t*keys.size()/workers; i<(t+1)*keys.size()/workers; ++i)
            sorted[offsets[t][keys[i]>>56]++]=keys[i];

    std::vector<Word> repeated;
#pragma omp parallel for schedule(dynamic,1)
    for (unsigned b=0; b<256; ++b) {
        std::sort(sorted.begin()+starts[b],sorted.begin()+starts[b+1]);
        for (size_t i=starts[b]+1; i<starts[b+1]; ++i)
            if (sorted[i]==sorted[i-1]) {
#pragma omp critical
                repeated.push_back(sorted[i]);
            }
    }
    std::vector<Word> controls(keys.begin()+genuine,keys.end());
    std::sort(controls.begin(),controls.end());
    std::sort(repeated.begin(),repeated.end());
    if (repeated!=controls || std::adjacent_find(controls.begin(),controls.end())!=controls.end())
        throw std::runtime_error("unexpected duplicate 64-bit signature");
}

void check(const char *path, int workers) {
    const Word endian_test=1;
    if (*reinterpret_cast<const unsigned char *>(&endian_test)!=1)
        throw std::runtime_error("the coordinate bank uses little-endian words");
    std::ifstream input(path,std::ios::binary | std::ios::ate);
    if (!input || input.tellg()!=std::streamoff(roots*sizeof(Coordinates)))
        throw std::runtime_error("incorrect normal-coordinate catalogue size");
    std::vector<Coordinates> source(roots);
    input.seekg(0);
    if (!input.read(reinterpret_cast<char *>(source.data()),roots*sizeof(Coordinates)))
        throw std::runtime_error("cannot read normal-coordinate catalogue");
    Coordinates zero{}, one{};
    one.fill(~Word(0));
    one.back()=(Word(1)<<(n%64))-1;
    for (const auto &row : source)
        if (row.back()>>(n%64) || row==zero || row==one)
            throw std::runtime_error("invalid sparse-root coordinate record");
    const GF2XModulus field(cyclotomic());
    // (1+Z^j)^1229 has one term for each submask of 1229. The exponents
    // corresponding to 0 and 1229 cancel modulo Z^1229-1, leaving 62.
    std::array<std::array<unsigned short,62>,columns> offsets{};
    for (unsigned j=1; j<=max_gap; ++j) {
        size_t k=0;
        for (unsigned a=1; a<n; ++a)
            if ((a&~n)==0) offsets[j].at(k++)=(n-(j*a)%n)%n;
        if (k!=62) throw std::runtime_error("incorrect binomial expansion");
    }
    const auto begin=omp_get_wtime();
    std::vector<Word> keys(genuine+3);
#pragma omp parallel for schedule(dynamic,32)
    for (size_t i=0; i<roots; ++i) {
        const auto code=orbit_tag(source[i],field);
        keys[i*columns]=code[0];
        // lows[k] is cyclic coefficients k through k+63 of the root's tag.
        std::array<Word,n> lows{};
        Word word=code[0];
        for (unsigned k=0; k<n; ++k) {
            lows[k]=word;
            word=(word>>1) | (Word(bit(code,(k+64)%n))<<63);
        }
        for (unsigned j=1; j<=max_gap; ++j) {
            Word sum=0;
            for (auto k : offsets[j]) sum^=lows[k];
            keys[i*columns+j]=sum;
        }
    }
    const std::array<unsigned,3> rows{7,15,31}, gaps{0,1,max_gap}, shifts{278,137,759};
    for (size_t i=0; i<rows.size(); ++i) {
        const auto v=planted(source[rows[i]],gaps[i],shifts[i],i!=1);
        keys[genuine+i]=orbit_tag(v,field)[0];
        if (keys[genuine+i]!=keys[rows[i]*columns+gaps[i]])
            throw std::runtime_error("planted rotation or translation failed");
    }
    check_distinct(keys,workers);
    std::cout << roots << " root orbits and " << roots*max_gap << " two-conjugate sum orbits.\n"
              << genuine << " distinct coefficient windows, three planted duplicates.\n"
              << "Verified in " << omp_get_wtime()-begin << " seconds.\n";
}
} // namespace

int main(int argc,char **argv) {
    if (argc!=2 && argc!=3) {
        std::cerr << "usage: sparse-additive-orbits coordinates.bin [threads]\n";
        return 2;
    }
    try {
        int workers=2;
        if (argc==3) {
            std::string v(argv[2]);
            auto r=std::from_chars(v.data(),v.data()+v.size(),workers);
            if (r.ec!=std::errc{} || r.ptr!=v.data()+v.size() || workers<1)
                throw std::invalid_argument("expected positive thread count");
        }
        omp_set_num_threads(workers);
        check(argv[1],workers);
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
