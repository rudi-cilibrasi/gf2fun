// Search mixed powers of a pentanomial root and its translate against calibrated norms.
#define main height_two_norms_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main
#include "sparse_orbit_directory_1229.hpp"

namespace {
template<class T>
std::vector<T> read_bank(const char* name, size_t rows) {
    std::ifstream input(name, std::ios::binary | std::ios::ate);
    if (!input || input.tellg() != std::streamoff(rows*sizeof(T)))
        throw std::runtime_error(std::string("wrong bank size: ")+name);
    std::vector<T> values(rows);
    input.seekg(0);
    if (!input.read(reinterpret_cast<char*>(values.data()),rows*sizeof(T)))
        throw std::runtime_error("short input bank");
    return values;
}

using Sources = std::vector<std::array<CyclicValue,2>>;

Sources project(const char* name, const CyclicValue& anchor, bool calibration_only) {
    ZZ modulus, period, exponent, w0;
    if (!(std::cin >> modulus >> period >> exponent >> w0) || exponent <= 1 || (power2_ZZ(n)-1)%exponent != 0)
        throw std::runtime_error("incorrect field or projection exponent");
    const GF2XModulus field(binary(modulus));
    if (deg(field) != n) throw std::runtime_error("wrong field degree");
    std::vector<Bits> basis(n);
    for (int i=0; i<n; ++i) basis[i][i/64] |= 1UL << (i%64);
    CoordinateMap normal(binary(period),field,basis);
    auto project_value = [&](const GF2X& value) {
        return canonical(from_normal_basis(normal(PowerMod(value,exponent,field))));
    };
    if (project_value(binary(w0))!=anchor)
        throw std::runtime_error("original-field anchor differs from the first projected norm");
    auto input = read_bank<Bits>(name,319583);
    const GF2XModulus cycl(cyclotomic);
    for (size_t i : {size_t(0),input.size()/2,input.size()-1}) {
        GF2X r=GF2XFromBytes(reinterpret_cast<const unsigned char*>(input[i].data()),sizeof(Bits));
        GF2X s=r+1;
        auto direct = MulMod(PowerMod(r,5,field),InvMod(PowerMod(s,7,field),field),field);
        auto left = PowerMod(as_polynomial(project_value(r))%cyclotomic,5,cycl);
        auto right = PowerMod(as_polynomial(project_value(s))%cyclotomic,7,cycl);
        if (project_value(direct)!=canonical(MulMod(left,InvMod(right,cyclotomic),cycl)))
            throw std::runtime_error("mixed powers differ between the two field models");
    }
    if (calibration_only) return {};
    Sources result(input.size());
    #pragma omp parallel for schedule(dynamic,16)
    for (size_t i=0; i<input.size(); ++i) {
        GF2X r=GF2XFromBytes(reinterpret_cast<const unsigned char*>(input[i].data()),sizeof(Bits));
        for (int k=0; k<2; ++k) {
            result[i][k]=project_value(r+k);
        }
    }
    return result;
}

std::vector<CyclicValue> powers(const CyclicValue& value, int h, const GF2XModulus& field) {
    std::vector<CyclicValue> result(2*h+1);
    result[h]=canonical(GF2X(1));
    auto base=as_polynomial(value)%cyclotomic;
    for (int sign : {1,-1}) {
        if (sign<0) base=InvMod(base,cyclotomic);
        GF2X term(1);
        for (int i=1; i<=h; ++i) {
            MulMod(term,term,base,field);
            result[h+sign*i]=canonical(term);
        }
    }
    return result;
}

CyclicValue product(const CyclicValue& x,const CyclicValue& y,const GF2XModulus& field) {
    return canonical(MulMod(as_polynomial(x)%cyclotomic,as_polynomial(y)%cyclotomic,field));
}

struct Control { size_t row; int a,b,shift; };
constexpr std::array<Control,3> controls={{{0,2,5,137},{17,5,-7,413},{211,-3,1,83}}};

void scan(const Sources& sources, std::vector<CyclicValue>& norms, int h) {
    const GF2XModulus field(cyclotomic);
    const size_t genuine=norms.size();
    for (const auto& c:controls) {
        auto r=powers(sources[c.row][0],h,field), s=powers(sources[c.row][1],h,field);
        norms.push_back(frobenius(product(r[h+c.a],s[h+c.b],field),n-c.shift));
    }
    SparseDirectory directory(norms,true);
    size_t probes=0, candidates=0, planted=0, matches=0;
    std::array<bool,controls.size()> recovered{};
    #pragma omp parallel for schedule(dynamic,8) reduction(+:probes,candidates,planted,matches)
    for (size_t i=0; i<sources.size(); ++i) {
        auto left=powers(sources[i][0],h,field), right=powers(sources[i][1],h,field);
        std::vector<Window> windows(right.size());
        for (size_t k=0; k<right.size(); ++k) windows[k]=window(right[k]);
        for (int a=-h; a<=h; ++a) {
            for (int b=std::max(-h,-h-a); b<=std::min(h,h-a); ++b) {
                // Simultaneous squaring is already among the Frobenius shifts.
                if (!(a%2) && !(b%2)) continue;
                ++probes;
                auto w=product_window(left[h+a],windows[h+b]);
                if (!directory.possible(hash_index(w))) continue;
                ++candidates;
                auto z=product(left[h+a],right[h+b],field);
                if (orbit_window(z,0)!=w) throw std::runtime_error("incorrect product fingerprint");
                for (auto [j,shift]:directory.exact(z)) {
                    if (j<genuine) {
                        ++matches;
                        #pragma omp critical
                        std::cout << "match " << i << ' ' << a << ' ' << b << ' ' << j << ' ' << shift << '\n';
                    } else {
                        ++planted;
                        auto c=controls[j-genuine];
                        if (i==c.row && a==c.a && b==c.b && shift==c.shift) {
                            #pragma omp critical
                            recovered[j-genuine]=true;
                        }
                    }
                }
            }
        }
    }
    if (std::find(recovered.begin(),recovered.end(),false)!=recovered.end())
        throw std::runtime_error("missing mixed-power control");
    std::cout << "probes " << probes << " candidates " << candidates << " matches " << matches
              << " planted " << planted << '\n';
}
}

int main(int argc,char** argv) {
    if (argc!=5 && argc!=6) throw std::invalid_argument("expected sparse coordinates, signed linear bank, cubic bank and height");
    bool calibration_only = argc==6;
    if (calibration_only && std::string(argv[5])!="--check-coordinates")
        throw std::invalid_argument("unknown verification mode");
    int h=std::stoi(argv[4]);
    if (h<7 || h>256) throw std::invalid_argument("unsupported height");
    auto refs=read_bank<CyclicValue>(argv[2],2*count);
    auto roots=project(argv[1],refs.front(),calibration_only);
    if (calibration_only) {
        std::cout << "Checked the original anchor and three mixed powers in both field models.\n";
        return 0;
    }
    std::cerr << "projected " << roots.size() << " roots and translates\n";
    refs.resize(count);
    auto cubics=read_bank<CyclicValue>(argv[3],349867);
    refs.insert(refs.end(),cubics.begin(),cubics.end());
    scan(roots,refs,h);
}
