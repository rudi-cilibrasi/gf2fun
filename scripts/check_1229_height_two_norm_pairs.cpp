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

void make(const char *label_file, const char *positive_file, const char *signed_file) {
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
    std::vector<uint32_t> labels(count);
    input.read(reinterpret_cast<char *>(labels.data()), sizeof(labels[0]) * count);
    if (!input || input.peek() != EOF || labels.front() != 0 || labels.back() >= q * q ||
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

    // Precompute the ten conjugates of X^2+sX+m, for s,m in F_1024.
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
        for (int i = 0; i < q; ++i) {
            ct[j * q + i] = initial[i];
            st[j * q + i] = x2 + MulMod(x, initial[i], extension);
            if (j < 9)
                for (int k = 0; k < n % 10; ++k)
                    SqrMod(initial[i], initial[i], extension);
        }
        if (j < 9)
            for (int k = 0; k < n; ++k)
                SqrMod(x, x, extension);
    }
    std::vector<CyclicValue> values(count), inverse(count);
    bool lift_ok = true;
#pragma omp parallel for schedule(dynamic, 16) reduction(&& : lift_ok)
    for (size_t i = 0; i < count; ++i) {
        int s = labels[i] / q, m = labels[i] % q;
        GF2X v = st[s] + ct[m];
        for (int j = 1; j < 10; ++j)
            v = MulMod(v, st[j * q + s] + ct[j * q + m], extension);
        auto mapped = to_common(v);
        GF2X b = GF2XFromBytes(reinterpret_cast<const unsigned char *>(mapped.data()), sizeof(mapped));
        if (i % 8191 == 0 && CompMod(b, binary(common_mask), extension) != v)
            lift_ok = false;
        auto projected = PowerMod(b, K, field);
        auto normal = to_normal(projected);
        values[i] = canonical(from_normal_basis(normal));
    }
    if (!lift_ok)
        throw std::runtime_error("norm does not lift to the original field");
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
        if (argc != 4)
            throw std::runtime_error("expected labels, positive output and signed output");
        make(argv[1], argv[2], argv[3]);
        std::cout << "Generated all 524800 projected norms and their inverses.\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
