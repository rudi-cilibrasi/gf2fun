// Build with C++17, -O3 -march=native -fopenmp and NTL.
#define QUATERNARY_TWO_FACTOR_LIBRARY
#include "check_1229_quaternary_two_factor_search.cpp"

namespace {
constexpr int endpoints = 524800;
constexpr size_t support_count = 319583;
struct Signatures {
    Word direct, bilateral;
};

template<class T> std::vector<T> records(const char *file, size_t count) {
    std::ifstream input(file, std::ios::binary);
    std::vector<T> data(count);
    input.read(reinterpret_cast<char *>(data.data()), sizeof(T)*count);
    if (!input || input.peek() != EOF)
        throw std::runtime_error(std::string("incorrect record file: ") + file);
    return data;
}

// Symmetric representatives of the real field have zero constant term and
// even parity; their cyclic products preserve both properties. Each
// Z^j + Z^-j has absolute trace one. Sum the coefficients at positions 1..n.
Word real_trace(const GF2X &a) {
    constexpr int last = n/64;
    Word bits = 0;
    for (long j = 0; j < std::min<long>(last, a.xrep.length()); ++j)
        bits ^= a.xrep[j];
    if (a.xrep.length() > last)
        bits ^= a.xrep[last] & ((1UL << ((n%64)+1))-1);
    return __builtin_parityl(bits);
}

Signatures signatures(const GF2X &u, const GF2X &v, const GF2XModulus &ring) {
    const auto u2 = SqrMod(u, ring), v2 = SqrMod(v, ring);
    GF2X a = u, b = PowerMod(u, 1949, ring), c = PowerMod(v, 1949, ring);
    Signatures result{};
    for (int t = 0; t < 64; ++t) {
        result.direct |= real_trace(a) << t;
        result.bilateral |= (real_trace(b) ^ real_trace(c)) << t;
        if (t != 63) {
            MulMod(a, a, u2, ring);
            MulMod(b, b, u2, ring);
            MulMod(c, c, v2, ring);
        }
    }
    return result;
}

// Linear probing stores every nonzero query signature and resolves hash collisions
// by comparing all 64 bits. The sparse tables can then be streamed once.
class KeySet {
    std::vector<Word> slots;
    size_t mask;
public:
    explicit KeySet(const std::vector<Signatures> &values, bool bilateral) {
        size_t capacity = 1;
        while (capacity < 2*values.size()) capacity *= 2;
        mask = capacity-1;
        slots.resize(capacity);
        for (auto x : values) {
            Word key = bilateral ? x.bilateral : x.direct;
            if (!key) throw std::runtime_error("unexpected zero query key");
            size_t pos = hash_index(key) & mask;
            while (slots[pos] && slots[pos] != key) pos = (pos+1)&mask;
            slots[pos] = key;
        }
    }
    bool contains(Word key) const {
        if (!key) return false;
        size_t pos = hash_index(key) & mask;
        while (slots[pos] && slots[pos] != key) pos = (pos+1)&mask;
        return slots[pos] == key;
    }
};

void compare(const char *file, size_t count, const KeySet &keys) {
    std::ifstream input(file, std::ios::binary);
    std::vector<Word> buffer(1 << 17);
    for (size_t first = 0; first < count; first += buffer.size()) {
        size_t len = std::min(buffer.size(), count-first);
        input.read(reinterpret_cast<char *>(buffer.data()), len*sizeof(Word));
        if (!input) throw std::runtime_error("short sparse table");
        for (size_t j=0; j<len; ++j)
            if (keys.contains(buffer[j]))
                throw std::runtime_error(std::string("candidate signature at ") + file + ":" + std::to_string(first+j));
    }
    if (input.peek()!=EOF) throw std::runtime_error("extra sparse records");
    std::cout << "Checked " << count << " sparse signatures.\n";
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    GF2X cyclic(0,1);
    SetCoeff(cyclic,p);
    GF2XModulus ring(cyclic);
    for (int i=0; i<8; ++i) {
        ZZ a,b;
        Word direct, bilateral;
        if (!(std::cin >> a >> b >> direct >> bilateral))
            throw std::runtime_error("missing control");
        auto result = signatures(binary(a),binary(b),ring);
        if (result.direct != direct || result.bilateral != bilateral)
            throw std::runtime_error("incorrect control signature");
    }

    if (std::string(argv[1])=="--cubics") {
        const auto projected=records<CyclicValue>(argv[2],349867);
        std::vector<Signatures> results(projected.size());
        #pragma omp parallel for schedule(dynamic,32)
        for (size_t i=0;i<projected.size();++i) {
            auto u=as_polynomial(projected[i]);
            auto v=as_polynomial(canonical(InvMod(u%cyclotomic,cyclotomic)));
            results[i]=signatures(u,v,ring);
        }
        compare(argv[3],8*support_count,KeySet(results,false));
        KeySet bilateral(results,true);
        compare(argv[4],1226*support_count,bilateral);
        compare(argv[5],support_count,bilateral);
        std::cout<<"All "<<results.size()<<" projected irreducible cubics passed.\n";
        return 0;
    }

    const auto bank = records<CyclicValue>(argv[1], 2*endpoints);
    const auto labels = records<uint32_t>(argv[2], endpoints);
    std::vector<int> by_label(1 << 20, -1);
    for (int i=0;i<endpoints;++i) {
        if (labels[i] >= by_label.size() || by_label[labels[i]] != -1)
            throw std::runtime_error("invalid trace/norm label");
        by_label[labels[i]] = i;
    }

    std::vector<int> partner(endpoints, -1), first;
    for (int i=0;i<endpoints;++i) {
        const int label = labels[i];
        const int j = by_label[label ^ (label/1024) ^ 1];
        if (j < 0) throw std::runtime_error("translation label absent");
        partner[i] = j;
        if (i < j) first.push_back(i);
    }
    if (first.size()!=262144) throw std::runtime_error("incorrect translation-pair count");
    std::vector<Signatures> results(endpoints+2*first.size());
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i=0; i<results.size(); ++i) {
        bool singleton = i < endpoints;
        size_t k = singleton ? i : first[(i-endpoints)%first.size()];
        GF2X u=as_polynomial(bank[k]), v=as_polynomial(bank[endpoints+k]);
        if (!singleton) {
            size_t j = partner[k];
            bool ratio = i-endpoints >= first.size();
            MulMod(u,u,as_polynomial(bank[j+(ratio ? endpoints : 0)]),ring);
            MulMod(v,v,as_polynomial(bank[j+(ratio ? 0 : endpoints)]),ring);
        }
        results[i] = signatures(u,v,ring);
    }
    compare(argv[3],8*support_count,KeySet(results,false));
    KeySet bilateral(results,true);
    compare(argv[4],1226*support_count,bilateral);
    compare(argv[5],support_count,bilateral);
    std::cout << "All " << results.size() << " projected queries passed.\n";
}
