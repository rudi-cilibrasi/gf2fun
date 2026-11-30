// Find the monic denominator of least degree <=3 for each (sparse conjugate, quartic).
// Build with -O3 -std=c++17 -lntl -lgmp. The Python verifier supplies stdin.
#define main sparse_pencils_original_main
#include "check_1229_height_two_sparse_pencils.cpp"
#undef main
#define main quartic_incidence_original_main
#include "check_1229_seroussi_quartic_root_incidence.cpp"
#undef main
#include <memory>
#include <set>

namespace {
unsigned coefficient(const GF2E& x) {
    unsigned char bytes[2];
    BytesFromGF2X(bytes, rep(x), 2);
    return bytes[0] + 256U*bytes[1];
}

// A remainder tree evaluates one representative at all the prescribed quartic places.
class RemainderTree {
    size_t first, last;
    GF2EXModulus modulus;
    unique_ptr<RemainderTree> left, right;
public:
    RemainderTree(const vector<GF2EX>& places, size_t a, size_t b) : first(a), last(b) {
        if (b == a+1) {
            build(modulus, places[a]);
        } else {
            const size_t middle = (a+b)/2;
            left = make_unique<RemainderTree>(places, a, middle);
            right = make_unique<RemainderTree>(places, middle, b);
            build(modulus, left->modulus.val()*right->modulus.val());
        }
    }
    void evaluate(const GF2EX& value, vector<Residue>& values) const {
        GF2EX reduced;
        const GF2EX* use = &value;
        if (deg(value) >= deg(modulus)) {
            rem(reduced, value, modulus);
            use = &reduced;
        }
        if (left) {
            left->evaluate(*use, values);
            right->evaluate(*use, values);
        } else {
            for (int i=0; i<4; ++i) values[first][i] = coefficient(coeff(*use, i));
        }
    }
};

// Append a vector to an echelon basis. Upon dependence return its monic relation.
bool dependence(Residue value, unsigned h, array<Residue,4>& pivots,
                array<Residue,4>& words, Residue& word) {
    word.fill(0);
    word[h] = 1;
    for (unsigned i=0; i<4; ++i) {
        const unsigned c = value[i];
        if (!c) continue;
        if (pivots[i][i]) {
            for (unsigned k=i; k<4; ++k) value[k] ^= times[c][pivots[i][k]];
            for (unsigned k=0; k<=h; ++k) word[k] ^= times[c][words[i][k]];
        } else {
            for (unsigned k=i; k<4; ++k) pivots[i][k] = times[inverses[c]][value[k]];
            for (unsigned k=0; k<=h; ++k) words[i][k] = times[inverses[c]][word[k]];
            return false;
        }
    }
    return true;
}
ZZ encode_polynomial(const GF2X& value) {
    vector<unsigned char> bytes((deg(value)+8)/8);
    BytesFromGF2X(bytes.data(), value, bytes.size());
    return ZZFromBytes(bytes.data(), bytes.size());
}

int signed_orbits() {
    ZZ modulus, mask;
    if (!(cin >> modulus)) return 1;
    const GF2XModulus field(binary(modulus));
    if (deg(field)!=1229) return 1;
    std::set<ZZ> classes;
    while (cin >> mask) {
        if (mask<=0 || NumBits(mask)>1229) return 1;
        for (long power : {1, 3, 5, 7}) {
            const auto value = PowerMod(binary(mask), power, field);
            const auto minimal = MinPolyMod(value, field);
            if (deg(minimal)!=1229 || !IsZero(CompMod(minimal, value, field))) return 1;
            const auto key = min(encode_polynomial(minimal), encode_polynomial(reverse(minimal)));
            if (!classes.insert(key).second) return 1;
        }
    }
    if (!cin.eof()) return 1;
    cout << classes.size() << '\n';
    return 0;
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "--signed-orbits") return signed_orbits();
    if (argc != 1) return 1;
    init_base();
    GF2E::init(binary(to_ZZ(0x409)));
    ZZ modulus, representative;
    if (!(cin >> modulus >> representative)) return 1;
    const GF2EX f = unpack(modulus, 10);
    const GF2EXModulus field(f);
    GF2EX r = unpack(representative, 1) % f, x;
    SetCoeff(x,1);
    const auto initial = r;
    if (deg(f)!=1229) return 1;

    vector<uint64_t> masks;
    vector<GF2EX> places;
    vector<Quartic> local_fields;
    uint64_t mask;
    while (cin >> mask) {
        if ((mask>>40)!=1 || (!masks.empty() && mask<=masks.back())) return 1;
        masks.push_back(mask);
        places.push_back(unpack(conv<ZZ>(mask), 10));
        local_fields.emplace_back(mask);
    }
    if (!cin.eof() || masks.size()!=1508) return 1;
    RemainderTree tree(places, 0, places.size());
    vector<Residue> f_mod(masks.size()), r_mod(masks.size());
    tree.evaluate(f, f_mod);
    for (unsigned j=0; j<1229; ++j) {
        tree.evaluate(r, r_mod);
        auto shifted = r;
        array<unsigned,3> leading;
        for (unsigned h=0; h<3; ++h) {
            leading[h] = coefficient(coeff(shifted,1228));
            if (h<2) shifted=MulMod(x,shifted,field);
        }
        for (size_t i=0; i<masks.size(); ++i) {
            array<Residue,4> pivots{}, words{};
            auto y = r_mod[i];
            for (unsigned h=0; h<4; ++h) {
                Residue word{};
                if (dependence(y, h, pivots, words, word)) {
                    uint64_t d = 0;
                    for (int k=h; k>=0; --k) d = (d<<10) + word[k];
                    cout << j << ' ' << masks[i] << ' ' << h << ' ' << d << '\n';
                    break;
                }
                if (h<3) {
                    y = local_fields[i].times_x(y);
                    for (unsigned k=0; k<4; ++k) y[k] ^= times[leading[h]][f_mod[i][k]];
                }
            }
        }
        SqrMod(r,r,field);
        if ((r==initial)!=(j==1228)) return 1;
    }
}
