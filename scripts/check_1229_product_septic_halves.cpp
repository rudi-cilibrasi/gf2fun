// Expand the final quartics and sextics in parallel, verifying each unprojected equation.
// Build with g++ -O3 -std=c++17 -fopenmp check_1229_product_septic_halves.cpp -lntl -lgmp
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"
#include <omp.h>
#include <climits>

using Term = std::pair<long, long>;
struct Parent {
    ZZ mask;
    long exponent, index;
};

int main() {
    static_assert(sizeof(long) >= 8);
    ZZ modulus;
    long size;
    if (!(std::cin >> modulus >> size) || size != 51686) return 1;
    GF2X f = from_integer(modulus);
    if (deg(f) != 1229 || !IterIrredTest(f)) return 1;
    GF2XModulus model(f);
    std::vector<Parent> parents(size);
    for (auto& p : parents) {
        if (!(std::cin >> p.mask >> p.exponent >> p.index) || p.index < 1 ||
            p.exponent < -1048576 || p.exponent > 1048576) return 1;
    }
    std::vector<Term> terms;
    long mask, weight;
    while (std::cin >> mask >> weight) {
        if (mask < 2 || mask >= (1L<<61) || weight < -(1L<<32) || weight > (1L<<32)
            || terms.size() >= 200000) return 1;
        terms.emplace_back(mask, weight);
    }
    if (!std::cin.eof()) return 1;
    const auto initial = terms.size();
    terms.reserve(initial+1029*size);
    long long work = 0;
#pragma omp parallel
    {
        std::vector<Term> local;
        local.reserve(1029*(size/omp_get_num_threads()+200));
#pragma omp for schedule(dynamic,16)
        for (long i = 0; i < size; ++i) {
            const auto& p = parents[i];
            GF2X parent = from_integer(p.mask);
            if ((deg(parent) != 80 && deg(parent) != 120) || !IterIrredTest(parent))
                throw std::invalid_argument("invalid parent");
            GF2E::init(parent);
            QuadraticTarget target(deg(parent));
            Matrix matrix;
            if (find_pencil(target,p.index-1,1,true,matrix) != p.index)
                throw std::invalid_argument("bad line");
            auto edges = expand(target,matrix);
            verify_field_identity(parent,edges,model);
            for (const auto& [x, mult] : edges) {
                if (NumBits(x)>61 || mult[0]>61500 || mult[1]>240)
                    throw std::logic_error("invalid edge");
                local.emplace_back(conv<long>(x),p.exponent*(mult[0]-1024*mult[1]));
            }
#pragma omp atomic
            work += 1;
        }
#pragma omp critical
        terms.insert(terms.end(),local.begin(),local.end());
    }
    if (work != size) return 1;
    std::sort(terms.begin(),terms.end());
    std::map<long,long> counts;
    std::cout << "edges " << terms.size()-initial << '\n';
    for (size_t i = 0; i < terms.size();) {
        long x = terms[i].first;
        __int128 e = 0;
        do { e += terms[i++].second; } while (i < terms.size() && terms[i].first == x);
        if (e == 0) continue;
        if (e > LONG_MAX || e < LONG_MIN) return 1;
        long d = 63-__builtin_clzl(x);
        if (d < 1 || (40%d && 60%d)) return 1;
        ++counts[d];
        if (20%d == 0) std::cout << "small " << x << ' ' << long(e) << '\n';
    }
    for (auto [d, n] : counts) std::cout << "count " << d << ' ' << n << '\n';
}
