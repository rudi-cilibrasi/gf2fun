// Check norms in the original degree-12290 height-two field, then compare
// the selected subset products in each primary component of the binary field.
// Build with C++17, -O3 -march=native -fopenmp, NTL, GMP and GF2X.
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main
#include <set>

namespace {
using namespace NTL;

ZZ number() {
    ZZ v;
    if (!(std::cin >> v) || v < 0) throw std::runtime_error("missing nonnegative integer");
    return v;
}

class PrimeNorm {
    const GF2XModulus& extension;
    std::array<GF2X, 10> xs;
    std::array<std::array<GF2X, 1024>, 10> constants;
public:
    PrimeNorm(const GF2XModulus& f, const GF2X& theta) : extension(f) {
        xs[0] = GF2X(1, 1);
        for (int j = 0; j < 10; ++j) {
            if (j) {
                xs[j] = xs[j-1];
                for (int i = 0; i < n; ++i) SqrMod(xs[j], xs[j], extension);
            }
            GF2X twist = theta;
            for (int i = 0; i < (n*j)%10; ++i) SqrMod(twist, twist, extension);
            GF2X power(1);
            for (int i = 0; i < 10; ++i) {
                for (int k = 0; k < (1 << i); ++k) constants[j][k+(1<<i)] = constants[j][k] + power;
                MulMod(power, power, twist, extension);
            }
        }
    }
    GF2X operator()(const ZZ& polynomial) const {
        if (polynomial <= 0) throw std::runtime_error("zero norm argument");
        GF2X result(1);
        for (int j = 0; j < 10; ++j) {
            GF2X value;
            for (long i = (NumBits(polynomial)-1)/10; i >= 0; --i) {
                MulMod(value, value, xs[j], extension);
                value += constants[j][conv<long>((polynomial >> (10*i)) % 1024)];
            }
            MulMod(result, result, value, extension);
        }
        return result;
    }
};

std::vector<GF2X> half_products(const std::vector<GF2X>& terms, int first, const GF2XModulus& f) {
    std::vector<GF2X> values(1024);
    values[0] = GF2X(1);
    for (int mask = 1; mask < 1024; ++mask)
        values[mask] = MulMod(values[mask & (mask-1)], terms[first+__builtin_ctz(mask)], f);
    return values;
}

void check(const char* path) {
    const GF2XModulus extension(binary(number()));
    const GF2X theta = binary(number()), period = binary(number()), generator = binary(number());
    const GF2XModulus field(binary(number()));
    const GF2X common_period = binary(number());
    const ZZ known = number(), group = power2_ZZ(n)-1, cofactor = group / known;
    const GF2X w0 = binary(number()), root = binary(number());
    std::array<ZZ, 4> primes;
    ZZ check_known(1);
    for (auto& p : primes) { p = number(); check_known *= p; }
    if (group % known != 0 || check_known != known || deg(extension)!=12290 || deg(field)!=n ||
        CompMod(common_period,generator,extension)!=period)
        throw std::runtime_error("incorrect field or primary decomposition");
    std::vector<Bits> image(n);
    GF2X a = common_period;
    for (auto& v : image) { v = low_bits(a); SqrMod(a,a,field); }
    const CoordinateMap to_common(period,extension,image);
    const PrimeNorm norm(extension,theta);
    auto value = [&](const ZZ& packed) {
        auto original = norm(packed);
        auto words = to_common(original);
        auto v = GF2XFromBytes(reinterpret_cast<const unsigned char*>(words.data()),sizeof(words));
        if (CompMod(v,generator,extension)!=original) throw std::runtime_error("norm does not lift");
        return v;
    };
    // W0=N_{L/H}(x) is the E/H norm of x^2.
    if (value(power2_ZZ(20)) != w0) throw std::runtime_error("incorrect anchor norm");
    const auto anchor = PowerMod(w0,known,field);
    std::vector<GF2X> scalar;
    for (int j = 0; j < 20; ++j) {
        const auto term = value(number());
        const ZZ e = number();
        if (e >= cofactor || PowerMod(term,known,field)!=PowerMod(anchor,e,field))
            throw std::runtime_error("incorrect source norm logarithm");
        scalar.push_back(term);
    }
    const ZZ m = 10*power2_ZZ(654);
    const ZZ total_log = number();
    GF2X solved(1), large(1), quartics(1);
    // P_643, the two linears, and the B-quadratic. Then the literal cubic,
    // the three large primes, and the remaining 240 prescribed quartics.
    for (int j = 0; j < 4; ++j) solved = MulMod(solved,value(number()),field);
    const auto cubic = value(number());
    for (int j = 0; j < 3; ++j) large = MulMod(large,value(number()),field);
    for (int j = 0; j < 240; ++j) quartics = MulMod(quartics,value(number()),field);
    if (std::cin >> std::ws && !std::cin.eof()) throw std::runtime_error("trailing source");
    const auto multiplier = MulMod(PowerMod(MulMod(solved,cubic,field),2048,field),
                                   InvMod(SqrMod(quartics,field),field),field);
    const auto residual = MulMod(PowerMod(large,2048,field),SqrMod(quartics,field),field);
    if (MulMod(multiplier,residual,field)!=PowerMod(root,m,field) || GCD(total_log,cofactor)!=1 ||
        PowerMod(multiplier,known,field)!=PowerMod(anchor,total_log,field))
        throw std::runtime_error("incorrect literal Seroussi reduction");
    for (const auto& p : primes)
        if (IsOne(PowerMod(multiplier,group/p,field))) throw std::runtime_error("nonprimitive multiplier");
    std::cout<<"Verified the literal 240-quartic and three-place residual with a primitive multiplier.\n";

    std::ifstream masks(path,std::ios::binary);
    std::vector<uint32_t> selected(36871);
    if (!masks.read(reinterpret_cast<char*>(selected.data()),selected.size()*sizeof(uint32_t)) ||
        masks.peek()!=EOF || selected.front()!=0)
        throw std::runtime_error("incorrect mask bank");
    for (const auto& p : primes) {
        std::vector<GF2X> terms;
        const ZZ power = group / p;
        for (const auto& v : scalar) terms.push_back(PowerMod(v,power,field));
        auto left = half_products(terms,0,field), right = half_products(terms,10,field);
        const std::array<GF2X,3> targets = {PowerMod(root,(m%p)*power,field),
                                           PowerMod(root+1,(m%p)*power,field), GF2X(1)};
        std::set<Bits> distinct;
        for (uint32_t mask : selected) {
            if (mask >= (1U<<20)) throw std::runtime_error("invalid subset mask");
            auto z = MulMod(left[mask & 1023],right[mask >> 10],field);
            distinct.insert(low_bits(z));
            for (int j = 0; j < 3; ++j)
                if (z == targets[j]) std::cout<<"exception "<<p<<" "<<j<<" "<<mask<<"\n";
        }
        if (distinct.size()!=selected.size()) throw std::runtime_error("primary subset collision");
        std::cout<<"distinct "<<p<<" "<<distinct.size()<<"\n";
    }
}
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("expected the little-endian subset mask file");
    check(argv[1]);
}
