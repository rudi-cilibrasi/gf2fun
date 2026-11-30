// Replay compact Seroussi equations in the common binary field using NTL.
// The coordinates use the 160-byte little-endian rows of the quartic order checker.
// Build with C++17, -O3, -fopenmp, -lntl and -lgmp.
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main

template<class T>
std::vector<T> read_vector(const char *path) {
    std::ifstream f(path, std::ios::binary | std::ios::ate);
    const auto size = f.tellg();
    if (size < 0 || size % sizeof(T)) throw std::runtime_error("invalid vector length");
    std::vector<T> rows(static_cast<std::size_t>(size)/sizeof(T));
    f.seekg(0);
    if (!f.read(reinterpret_cast<char *>(rows.data()), size)) throw std::runtime_error("short vector");
    return rows;
}

GF2X from_bits(const Bits& row) {
    return GF2XFromBytes(reinterpret_cast<const unsigned char *>(row.data()),sizeof(row));
}

int main(int argc, char** argv) {
    if (argc < 4) throw std::runtime_error("expected powers or equations mode");
    ZZ mod, known;
    if (!(std::cin >> mod >> known)) throw std::runtime_error("missing binary field parameters");
    const GF2XModulus field(binary(mod));
    if (deg(field) != n) throw std::runtime_error("incorrect common field degree");
    auto values=read_vector<Bits>(argv[2]); // anchor first
    if (values.size()<2) throw std::runtime_error("no target values");
    if (std::string(argv[1])=="powers" && (argc==4 || argc==5)) {
        order_census(values,field,known,argv[3],argc==5 ? argv[4] : nullptr);
        return 0;
    }
    if (std::string(argv[1])!="equations" || argc!=9)
        throw std::runtime_error("equations needs the column bank, pointers, column indices, offset coordinates, flags and logs");
    const auto bank=read_vector<Bits>(argv[3]);
    const auto ptr=read_vector<uint32_t>(argv[4]), col=read_vector<uint32_t>(argv[5]);
    if (bank.size()!=(1U<<18) || ptr.size()!=values.size() || ptr.front()!=0 ||
        ptr.back()!=col.size() || !std::is_sorted(ptr.begin(),ptr.end()) ||
        std::any_of(col.begin(),col.end(),[&](auto j){return j>=bank.size();}))
        throw std::runtime_error("invalid compact column lists");
    std::vector<GF2X> points;
    points.reserve(bank.size());
    for (const auto &row:bank) points.push_back(from_bits(row));
    #pragma omp parallel for schedule(dynamic,32)
    for (size_t i=1;i<values.size();++i) {
        GF2X product(1);
        for (auto j=ptr[i-1];j<ptr[i];++j) MulMod(product,product,points[col[j]],field);
        GF2X target=from_bits(values[i]);
        for (int j=0;j<10;++j) SqrMod(target,target,field);
        values[i]=low_bits(MulMod(target,InvMod(product,field),field));
    }
    std::ofstream out(argv[6], std::ios::binary);
    out.write(reinterpret_cast<const char *>(values.data()),values.size()*sizeof(Bits));
    if (!out) throw std::runtime_error("failed to write scalar offsets");
    order_census(values,field,known,argv[7],argv[8]);
}
