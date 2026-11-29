// Replay the Lang point and norm projections for the genus-two degree-1229 model.
// Build with c++ -O3 -std=c++17 -fopenmp check_1229_jacobian_transfer.cpp -lntl.
#include "projected_trace_cache_1229.hpp"
#include <NTL/GF2EXFactoring.h>
#include <algorithm>
#include <iostream>

using namespace NTL;
using projected_trace_cache_1229::Word;
using projected_trace_cache_1229::binary;
using projected_trace_cache_1229::signature;

namespace {
GF2E frobenius(GF2E value, long k) {
    for (long i = 0; i < k; ++i) sqr(value, value);
    return value;
}

GF2EX conjugate(GF2EX value, long k) {
    for (long i = 0; i <= deg(value); ++i) SetCoeff(value, i, frobenius(coeff(value, i), k));
    return value;
}

GF2E constant(long bits, const GF2E& z) {
    GF2E value;
    for (int j = 4; j >= 0; --j) value = value*z + ((bits >> j) & 1);
    return value;
}

GF2X composite_modulus() {
    GF2E::init(binary(to_ZZ(37)));
    GF2E z = to_GF2E(GF2X(1,1));
    GF2EX X, product = to_GF2EX(1);
    SetX(X);
    for (int i = 0; i < 5; ++i) {
        const auto a = X+z;
        product *= power(a,1229)+power(a,15)+power(a,6)+sqr(a)+1;
        sqr(z,z);
    }
    GF2X f;
    for (long i = 0; i <= deg(product); ++i) {
        const auto c = coeff(product,i);
        if (IsOne(c)) SetCoeff(f,i);
        else if (!IsZero(c)) throw std::logic_error("nonbinary coefficient norm");
    }
    if (deg(f) != 6145 || !IterIrredTest(f)) throw std::logic_error("invalid composite field");
    return f;
}

ZZ pack(const GF2X& f) {
    std::vector<unsigned char> bytes(NumBytes(f));
    BytesFromGF2X(bytes.data(),f,bytes.size());
    return ZZFromBytes(bytes.data(),bytes.size());
}

void point() {
    GF2E::init(composite_modulus());
    GF2EX X;
    SetX(X);
    const GF2E t = to_GF2E(GF2X(1,1));
    const GF2EX phi = power(X,5)+sqr(X)+1;
    GF2EXModulus small(phi);
    const GF2EX a = X+t;
    const auto linear = GCD(PowerMod(a,1229,small)+PowerMod(a,15,small)
                          +PowerMod(a,6,small)+sqr(a)+1,phi);
    if (deg(linear) != 1) throw std::logic_error("ambiguous constant embedding");
    const GF2E z = ConstTerm(linear), r = t+z;
    if (frobenius(z,5) != z || !IsZero(power(r,1229)+power(r,15)+power(r,6)+sqr(r)+1))
        throw std::logic_error("invalid Seroussi embedding");
    const GF2EX h = power(X,3)+X+1, f = h*(X*z+sqr(X)*(sqr(z)+1));
    GF2EX u = sqr(X), v, ut = sqr(X), vt;
    for (auto p : {&u,&v}) for (int i = 0; i < 2; ++i) {
        ZZ bits;
        if (!(std::cin >> bits) || bits < 0 || NumBits(bits) > 6145) throw std::invalid_argument("bad point");
        SetCoeff(*p,i,to_GF2E(binary(bits)));
    }
    for (auto p : {&ut,&vt}) for (int i = 0; i < 2; ++i) {
        long bits;
        if (!(std::cin >> bits) || bits < 0 || bits >= 32) throw std::invalid_argument("bad translation");
        SetCoeff(*p,i,constant(bits,z));
    }
    if (!IsZero((sqr(v)+h*v+f)%u) || !IsZero((sqr(vt)+h*vt+f)%ut))
        throw std::logic_error("invalid divisor");
    const GF2EX chord = v+u*(((v+vt)*InvMod(u%ut,ut))%ut);
    GF2EX quotient;
    if (!divide(quotient,sqr(chord)+h*chord+f,u*ut) || deg(quotient) != 2)
        throw std::logic_error("invalid addition chord");
    MakeMonic(quotient);
    if (quotient != conjugate(u,5) || (chord+h)%quotient != conjugate(v,5))
        throw std::logic_error("Lang translation failed");
    std::array<GF2EX,5> orbit;
    orbit[0] = u;
    for (int j = 1; j < 5; ++j) orbit[j] = conjugate(orbit[j-1],1229);
    for (int i = 0; i < 32; ++i) {
        const GF2E s = constant(i,z), c = eval(f,s)/sqr(eval(h,s));
        GF2E tr = c;
        for (int j = 1; j < 5; ++j) tr = sqr(tr)+c;
        if (!IsZero(tr)) continue;
        GF2E norm = to_GF2E(1), arg = s;
        for (const auto& polynomial : orbit) {
            norm *= eval(polynomial,arg);
            arg = frobenius(arg,4); // 1229 mod 5
        }
        if (IsZero(norm)) throw std::logic_error("zero theta evaluation");
        std::cout << i << ' ' << pack(rep(norm)) << '\n';
    }
}

void weights() {
    ZZ mask;
    if (!(std::cin >> mask)) throw std::invalid_argument("missing field");
    GF2XModulus field(binary(mask));
    long low = 1230, high = 0, count = 0;
    while (std::cin >> mask) {
        const auto p = MinPolyMod(binary(mask),field,1229);
        if (deg(p) != 1229) throw std::logic_error("degree drop");
        low = std::min(low,weight(p)); high = std::max(high,weight(p)); ++count;
    }
    std::cout << count << ' ' << low << ' ' << high << '\n';
}

void reference_keys(const std::string& path) {
    ZZ k, modulus;
    long n;
    if (!(std::cin >> k >> modulus >> n) || n != 1304685) throw std::invalid_argument("bad reference list");
    std::vector<ZZ> masks(n);
    for (auto& mask : masks) if (!(std::cin >> mask)) throw std::invalid_argument("missing reference");
    const auto f = binary(modulus);
    std::vector<Word> words(n);
    #pragma omp parallel
    {
        const GF2XModulus field(f);
        const auto trace = TraceVec(f);
        #pragma omp for schedule(dynamic,64)
        for (long i = 0; i < n; ++i)
            words[i] = signature(ProjectPowers(trace,128,PowerMod(binary(masks[i]),k,field),field),1);
    }
    std::ofstream out(path,std::ios::binary);
    for (Word w : words) for (int j = 0; j < 8; ++j) out.put(static_cast<char>(w >> (8*j)));
    out.close();
    if (!out) throw std::runtime_error("reference cache write failed");
}

std::vector<Word> read_keys(const char* path, long count) {
    std::ifstream input(path,std::ios::binary);
    std::vector<Word> out(count);
    for (auto& word : out) {
        word = 0;
        for (int j = 0; j < 8; ++j) {
            int c = input.get();
            if (c < 0) throw std::runtime_error("truncated cache");
            word |= Word(c) << (8*j);
        }
    }
    if (input.peek() != EOF) throw std::runtime_error("extra keys");
    std::sort(out.begin(),out.end());
    return out;
}

void scan(const char* sparse_path, const char* ref_path) {
    ZZ modulus, generator, k, dense, ref;
    if (!(std::cin >> modulus >> generator >> k >> dense >> ref)) throw std::invalid_argument("bad search inputs");
    auto sp = read_keys(sparse_path, 2556664), refs = read_keys(ref_path,1304685);
    const auto f = binary(modulus);
    const GF2XModulus field(f), reference_field(binary(dense));
    const auto trace = TraceVec(f);
    auto in = [](const auto& keys, Word x){ return std::binary_search(keys.begin(),keys.end(),x); };
    if (!in(sp,signature(ProjectPowers(trace,128,PowerXMod(k,field),field),1)) ||
        !in(refs,signature(ProjectPowers(TraceVec(reference_field.val()),128,
              PowerMod(binary(ref),k,reference_field),reference_field),1)))
        throw std::logic_error("missing positive control");
    std::vector<GF2X> orbit{PowerMod(binary(generator),k,field)}, left, inverse;
    for (int i = 1; i <= 1229; ++i) {
        auto t = orbit.back();
        for (int j = 0; j < 5; ++j) SqrMod(t,t,field);
        orbit.push_back(t);
    }
    if (orbit.back() != orbit.front()) throw std::logic_error("incorrect theta period");
    for (int i = 0; i <= 614; ++i) {
        auto t = MulMod(orbit[i],orbit[(1229-i)%1229],field);
        left.push_back(t); inverse.push_back(InvMod(t,f));
    }
    long hits = 0;
    #pragma omp parallel for reduction(+:hits) schedule(dynamic,4)
    for (int i = 0; i <= 614; ++i) {
        const GF2XModulus local(f);
        for (int j = 0; j <= 614; ++j) if (i != j) {
            auto w = signature(ProjectPowers(trace,128,MulMod(left[i],inverse[j],local),local),1);
            hits += in(sp,w) || in(refs,w);
        }
    }
    if (hits) throw std::runtime_error("a projected signature matches");
    std::cout << "Verified 377610 ordered ratios against both projected catalogues.\n";
}
} // namespace

int main(int argc,char** argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "point") point();
        else if (argc == 2 && std::string(argv[1]) == "weights") weights();
        else if (argc == 3 && std::string(argv[1]) == "build-reference") reference_keys(argv[2]);
        else if (argc == 4 && std::string(argv[1]) == "scan") scan(argv[2],argv[3]);
        else if (argc == 3 && std::string(argv[1]) == "build") {
            ZZ k;
            long n;
            if (!(std::cin >> k >> n) || k <= 0 || n != 319583) throw std::invalid_argument("invalid sparse input");
            std::vector<sparse_traces_1229::Taps> supports(n);
            for (auto& t : supports)
                if (!(std::cin >> t[0] >> t[1] >> t[2])) throw std::invalid_argument("incomplete sparse supports");
            projected_trace_cache_1229::build_cache(argv[2],supports,k);
        }
        else return 2;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
