// Evaluate many signed lists from a common original-field value bank.
#include <map>
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main

template <class T> std::vector<T> read_vector(const char *path) {
    std::ifstream f(path, std::ios::binary | std::ios::ate);
    const auto size = f.tellg();
    if (size < 0 || size % sizeof(T))
        throw std::runtime_error("invalid vector length");
    std::vector<T> rows(static_cast<std::size_t>(size) / sizeof(T));
    f.seekg(0);
    if (!f.read(reinterpret_cast<char *>(rows.data()), size))
        throw std::runtime_error("short vector");
    return rows;
}

GF2X from_bits(const Bits &row) {
    return GF2XFromBytes(reinterpret_cast<const unsigned char *>(row.data()), sizeof(row));
}

int main(int argc, char **argv) {
    if (argc != 6)
        throw std::runtime_error("expected bank,pointers,indices,weights,output");
    NTL::ZZ b;
    if (!(std::cin >> b))
        throw std::runtime_error("expected binary modulus");
    GF2XModulus mod(binary(b));
    auto bank = read_vector<Bits>(argv[1]);
    auto ptr = read_vector<uint32_t>(argv[2]), idx = read_vector<uint32_t>(argv[3]);
    auto weights = read_vector<int32_t>(argv[4]);
    if (ptr.empty() || !std::is_sorted(ptr.begin(), ptr.end()) || ptr.front() ||
        ptr.back() != idx.size() || idx.size() != weights.size())
        throw std::runtime_error("invalid signed bank indices");
    std::vector<GF2X> base;
    for (auto &r : bank)
        base.push_back(from_bits(r));
    for (auto j : idx)
        if (j >= base.size())
            throw std::runtime_error("invalid column");
    std::vector<Bits> out(ptr.size() - 1);
#pragma omp parallel for schedule(dynamic, 8)
    for (size_t i = 0; i < out.size(); i++) {
        std::map<int, GF2X> a;
        for (auto j = ptr[i]; j < ptr[i + 1]; j++) {
            auto p = a.try_emplace(weights[j], GF2X(1)).first;
            MulMod(p->second, p->second, base[idx[j]], mod);
        }
        GF2X num(1), den(1);
        for (auto &[e, p] : a) {
            GF2X &z = (e < 0 ? den : num);
            MulMod(z, z, PowerMod(p, std::abs(e), mod), mod);
        }
        out[i] = low_bits(MulMod(num, InvMod(den, mod), mod));
    }
    std::ofstream file(argv[5], std::ios::binary);
    file.write(reinterpret_cast<char *>(out.data()), out.size() * sizeof(Bits));
    if (!file)
        throw std::runtime_error("cannot write signed products");
}
