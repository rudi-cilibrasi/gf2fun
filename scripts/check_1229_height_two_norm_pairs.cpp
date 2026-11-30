// Build with C++17, -O3 -march=native -fopenmp, NTL and GMP.
// The output format is the one consumed by the public two-factor orbit matcher.
#define QUATERNARY_TWO_FACTOR_LIBRARY
#include "check_1229_quaternary_two_factor_search.cpp"

namespace {
constexpr size_t count = 524800;
constexpr int q = 1024;
using Bits = NormalCoordinates;

Bits low_bits(const GF2X &value) {
    Bits out{};
    BytesFromGF2X(reinterpret_cast<unsigned char *>(out.data()), value, sizeof(out));
    return out;
}

void add(Bits &value, const Bits &term) {
    for (size_t k = 0; k < value.size(); ++k)
        value[k] ^= term[k];
}

bool bit(const Bits &value, int j) { return (value[j / 64] >> (j % 64)) & 1; }

// Restrict to the subspace spanned by the 1229 Frobenius conjugates of period.
// Eliminate on their low 1280 polynomial coefficients. Full rank is checked.
// In the target basis send conjugate i to image[i]; byte lookups then apply
// this F2-linear map to all 524800 norms.
class CoordinateMap {
    std::vector<Bits> table;

  public:
    CoordinateMap(GF2X period, const GF2XModulus &field, const std::vector<Bits> &image)
        : table(sizeof(Bits) * 256) {
        const int width = 8 * sizeof(Bits);
        std::vector<Bits> echelon(width), target(width);
        int rank = 0;
        for (int i = 0; i < n; ++i) {
            Bits v = low_bits(period), w = image[i];
            for (int j = width - 1; j >= 0; --j) {
                if (!bit(v, j))
                    continue;
                if (!bit(echelon[j], j)) {
                    echelon[j] = v;
                    target[j] = w;
                    ++rank;
                    break;
                }
                add(v, echelon[j]);
                add(w, target[j]);
            }
            SqrMod(period, period, field);
        }
        if (rank != n)
            throw std::runtime_error("dependent low-coordinate vectors");
        for (int j = 0; j < width; ++j) {
            Bits v{}, w{};
            v[j / 64] = 1UL << (j % 64);
            for (int k = j; k >= 0; --k) {
                if (bit(v, k) && bit(echelon[k], k)) {
                    add(v, echelon[k]);
                    add(w, target[k]);
                }
            }
            auto block = table.data() + 256 * (j / 8);
            const int mask = 1 << (j % 8);
            for (int a = 0; a < mask; ++a) {
                block[mask + a] = block[a];
                add(block[mask + a], w);
            }
        }
    }
    Bits operator()(const GF2X &x) const {
        const auto bits = low_bits(x);
        const auto bytes = reinterpret_cast<const unsigned char *>(bits.data());
        Bits result{};
        for (size_t i = 0; i < sizeof(bits); ++i)
            add(result, table[256 * i + bytes[i]]);
        return result;
    }
};

// Test all four known prime indices in the common 1229-bit field. With
// exponents, also check W_t^K=(W_0^K)^e_t for every canonical label.
void order_census(const std::vector<Bits> &norms, const GF2XModulus &field, const ZZ &K,
                  const char *output_file, const char *exponent_file) {
    std::array<ZZ, 4> primes;
    for (auto &p : primes)
        if (!(std::cin >> p) || p <= 1)
            throw std::runtime_error("missing known prime");
    const ZZ low = primes[0]*primes[1], high = primes[2]*primes[3];
    if (low*high != K)
        throw std::runtime_error("wrong known factorization");
    const ZZ group = power2_ZZ(n)-1, C = group/K;
    const size_t width = NumBytes(C);
    const size_t total = norms.size();
    std::vector<unsigned char> exponents;
    std::vector<std::array<GF2X,256>> fixed;
    if (exponent_file) {
        exponents.resize(width*total);
        std::ifstream packed(exponent_file,std::ios::binary);
        packed.read(reinterpret_cast<char *>(exponents.data()),exponents.size());
        if (!packed || packed.peek() != EOF || ZZFromBytes(exponents.data(),width) != 1)
            throw std::runtime_error("incorrect normalized exponent bank");
        auto a = PowerMod(GF2XFromBytes(reinterpret_cast<const unsigned char *>(norms[0].data()),sizeof(Bits)),K,field);
        fixed.resize(width);
        for (auto &row : fixed) {
            row[0] = GF2X(1);
            for (size_t j=1; j<row.size(); ++j)
                row[j] = MulMod(row[j-1],a,field);
            a = MulMod(row.back(),a,field);
        }
    }
    std::vector<unsigned char> flags(total);
    bool valid = true;
#pragma omp parallel for schedule(dynamic,32) reduction(&& : valid)
    for (size_t i=0; i<total; ++i) {
        const auto b = GF2XFromBytes(reinterpret_cast<const unsigned char *>(norms[i].data()),sizeof(Bits));
        const auto z = PowerMod(b,C,field);
        const auto first = PowerMod(z,high,field), last = PowerMod(z,low,field);
        unsigned char mask = 0;
        for (size_t j=0; j<4; ++j) {
            const bool failed = IsOne(PowerMod(j < 2 ? first : last,primes[j^1],field));
            if (failed) mask |= 1U << j;
            if ((failed || i%8191 == 0) && failed != IsOne(PowerMod(b,group/primes[j],field)))
                valid = false;
        }
        flags[i] = mask;
        if (exponent_file) {
            const auto *bytes = exponents.data()+width*i;
            GF2X expected(1);
            for (size_t j=0; j<width; ++j)
                expected = MulMod(expected,fixed[j][bytes[j]],field);
            if (ZZFromBytes(bytes,width) >= C || PowerMod(b,K,field) != expected)
                valid = false;
        }
    }
    if (!valid) throw std::runtime_error("original-field order or cofactor-power check failed");
    std::ofstream output(output_file,std::ios::binary);
    output.write(reinterpret_cast<const char *>(flags.data()),flags.size());
    if (!output) throw std::runtime_error("cannot write order flags");
}

void make(const char *label_file, const char *positive_file, const char *signed_file,
          const char *exponent_file=nullptr, bool coordinates_only=false, bool cubic=false) {
    ZZ modulus, theta_mask, period_mask, common_mask, base_mask, common_period, K;
    if (!(std::cin >> modulus >> theta_mask >> period_mask >> common_mask >> base_mask >>
          common_period >> K))
        throw std::runtime_error("invalid model parameters");
    const GF2XModulus extension(binary(modulus)), field(binary(base_mask)), cycl(cyclotomic);
    const GF2X theta = binary(theta_mask), period = binary(period_mask), alpha = binary(common_period);
    if (K <= 1 || deg(extension) != 12290 || deg(field) != n ||
        CompMod(alpha, binary(common_mask), extension) != period || (power2_ZZ(n) - 1) % K != 0)
        throw std::runtime_error("field or period mismatch");
    std::ifstream input(label_file, std::ios::binary);
    const size_t total=cubic ? 349867 : count;
    std::vector<uint32_t> labels(total);
    input.read(reinterpret_cast<char *>(labels.data()), sizeof(labels[0]) * total);
    if (!input || input.peek() != EOF || (!cubic && labels.front() != 0) || labels.back() >= q * q ||
        !std::is_sorted(labels.begin(), labels.end()) ||
        std::adjacent_find(labels.begin(), labels.end()) != labels.end())
        throw std::runtime_error("incorrect labels");

    std::vector<Bits> common_images(n), normal_images(n);
    GF2X a = alpha;
    for (int j = 0; j < n; ++j) {
        common_images[j] = low_bits(a);
        normal_images[j][j / 64] = 1UL << (j % 64);
        SqrMod(a, a, field);
    }
    const CoordinateMap to_common(period, extension, common_images),
        to_normal(alpha, field, normal_images);

    // Precompute ten conjugates, separating the two variable coefficients.
    std::vector<GF2X> initial(q), st(10 * q), ct(10 * q);
    std::array<GF2X, 10> powers;
    powers[0] = GF2X(1);
    for (int j = 1; j < 10; ++j)
        powers[j] = MulMod(powers[j - 1], theta, extension);
    for (int i = 1; i < q; ++i)
        initial[i] = initial[i & (i - 1)] + powers[__builtin_ctz(i)];
    GF2X x = GF2X(1, 1);
    for (int j = 0; j < 10; ++j) {
        const auto x2 = SqrMod(x, extension);
        const GF2X h=x2+x+initial[246];
        const GF2X constant=cubic ? MulMod(x,h,extension)+initial[6] : x2;
        const GF2X slope=cubic ? MulMod(initial[6],x,extension) : x;
        for (int i = 0; i < q; ++i) {
            ct[j * q + i] = cubic ? MulMod(initial[i],h,extension) : initial[i];
            st[j * q + i] = constant + MulMod(slope,initial[i],extension);
            if (j < 9)
                for (int k = 0; k < n % 10; ++k)
                    SqrMod(initial[i], initial[i], extension);
        }
        if (j < 9)
            for (int k = 0; k < n; ++k)
                SqrMod(x, x, extension);
    }
    const bool orders = signed_file == nullptr;
    std::vector<Bits> norms(orders || cubic ? total : 0);
    std::vector<CyclicValue> values(orders ? 0 : total);
    bool lift_ok = true;
#pragma omp parallel for schedule(dynamic, 16) reduction(&& : lift_ok)
    for (size_t i = 0; i < total; ++i) {
        int s = labels[i] / q, m = labels[i] % q;
        GF2X v = st[s] + ct[m];
        for (int j = 1; j < 10; ++j)
            v = MulMod(v, st[j * q + s] + ct[j * q + m], extension);
        auto mapped = to_common(v);
        GF2X b = GF2XFromBytes(reinterpret_cast<const unsigned char *>(mapped.data()), sizeof(mapped));
        if (i % 8191 == 0 && CompMod(b, binary(common_mask), extension) != v)
            lift_ok = false;
        if (orders || cubic)
            norms[i] = mapped;
        if (orders)
            continue;
        auto projected = PowerMod(b, K, field);
        auto normal = to_normal(projected);
        values[i] = canonical(from_normal_basis(normal));
    }
    if (!lift_ok)
        throw std::runtime_error("norm does not lift to the original field");
    if (cubic || coordinates_only) {
        std::ofstream out(positive_file,std::ios::binary);
        out.write(reinterpret_cast<const char*>(norms.data()),norms.size()*sizeof(Bits));
        if (!out) throw std::runtime_error("cannot write coordinate bank");
        if (cubic) {
            std::ofstream projected(signed_file,std::ios::binary);
            projected.write(reinterpret_cast<const char*>(values.data()),values.size()*sizeof(CyclicValue));
            if (!projected) throw std::runtime_error("cannot write cubic projections");
        }
        return;
    }
    if (orders) {
        order_census(norms,field,K,positive_file,exponent_file);
        return;
    }
    std::vector<CyclicValue> inverse(values.size());
    bool inverse_ok = true;
#pragma omp parallel for schedule(dynamic, 1) reduction(&& : inverse_ok)
    for (size_t start = 0; start < count; start += 1024) {
        size_t end = std::min(count, start + 1024);
        std::vector<GF2X> prefix(end - start + 1, GF2X(1));
        for (size_t i = start; i < end; ++i)
            prefix[i - start + 1] =
                MulMod(prefix[i - start], as_polynomial(values[i]) % cyclotomic, cycl);
        GF2X rev = InvMod(prefix.back(), cyclotomic);
        for (size_t i = end; i-- > start;) {
            inverse[i] = canonical(MulMod(rev, prefix[i - start], cycl));
            rev = MulMod(rev, as_polynomial(values[i]) % cyclotomic, cycl);
        }
        if (!IsOne(rev))
            inverse_ok = false;
    }
    if (!inverse_ok)
        throw std::runtime_error("batch inversion failed");
    std::ofstream positive(positive_file, std::ios::binary), both(signed_file, std::ios::binary);
    const size_t bytes = count * sizeof(CyclicValue);
    positive.write(reinterpret_cast<const char *>(values.data()), bytes);
    both.write(reinterpret_cast<const char *>(values.data()), bytes);
    both.write(reinterpret_cast<const char *>(inverse.data()), bytes);
    if (!positive || !both)
        throw std::runtime_error("cannot write norm bank");
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 5 && std::string(argv[1]) == "--cubics") {
            make(argv[2],argv[3],argv[4],nullptr,false,true);
            std::cout<<"Exported 349867 original cubic norms and their projections.\n";
            return 0;
        }
        if (argc == 4 && std::string(argv[1]) == "--coordinates") {
            make(argv[2],argv[3],nullptr,nullptr,true);
            std::cout<<"Exported all 524800 original norm coordinates.\n";
            return 0;
        }
        if ((argc == 4 || argc == 5) && std::string(argv[1]) == "--orders") {
            make(argv[2],argv[3],nullptr,argc == 5 ? argv[4] : nullptr);
            std::cout << "Verified four prime-index tests on all 524800 linear norms.\n";
            return 0;
        }
        if (argc != 4)
            throw std::runtime_error("expected labels, positive output and signed output");
        make(argv[1], argv[2], argv[3]);
        std::cout << "Generated all 524800 projected norms and their inverses.\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
