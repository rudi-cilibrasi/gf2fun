// Original-field norm evaluation and signed cofactor-orbit comparison.
// Build with C++17, -O3 -march=native -fopenmp -lntl -lgmp. See the Python driver.
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main
#include <unordered_map>

namespace {
constexpr int places = 1027, width = 118;
using Bytes = std::array<unsigned char,width>;

void verify(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Parameters {
    ZZ ext, theta, period_ext, generator, field, period, known, anchor;
    Parameters() {
        verify(bool(std::cin >> ext >> theta >> period_ext >> generator >> field >> period >> known >> anchor),
               "incomplete field parameters");
    }
};

void norms(const Parameters& p, const char* masks, const char* output) {
    const GF2XModulus ext(binary(p.ext)), h(binary(p.field));
    const GF2X g = binary(p.generator);
    GF2X a = binary(p.period);
    verify(deg(ext)==12290 && deg(h)==n && CompMod(a,g,ext)==binary(p.period_ext),
           "incorrect period embedding");
    std::vector<Bits> images(n);
    for (auto& image : images) {
        image = low_bits(a);
        SqrMod(a,a,h);
    }
    const CoordinateMap coordinates(binary(p.period_ext),ext,images);
    std::array<GF2X,10> x;
    std::vector<std::array<GF2X,q>> constants(10);
    GF2X root(1,1), theta=binary(p.theta);
    for (int j=0; j<10; ++j) {
        x[j] = root;
        GF2X power(1);
        for (int b=1; b<q; b*=2) {
            for (int k=0; k<b; ++k) constants[j][b+k] = constants[j][k]+power;
            power = MulMod(power,theta,ext);
        }
        for (int i=0; i<n; ++i) SqrMod(root,root,ext);
        for (int i=0; i<n%10; ++i) SqrMod(theta,theta,ext);
    }
    verify(root==GF2X(1,1) && theta==binary(p.theta),"incorrect Frobenius cycle");
    std::ifstream input(masks);
    std::ofstream out(output,std::ios::binary);
    for (int i=0; i<places; ++i) {
        ZZ mask;
        const int degree = i==0 ? 44 : (i==1025 ? 2 : 22);
        verify(bool(input>>mask) && (mask>>(10*degree))==1,"invalid relative polynomial");
        GF2X norm(1);
        for (int j=0; j<10; ++j) {
            GF2X value(1);
            for (int k=degree-1; k>=0; --k) {
                const long digit = conv<long>((mask>>(10*k))%q);
                value = MulMod(value,x[j],ext)+constants[j][digit];
            }
            norm = MulMod(norm,value,ext);
        }
        const Bits result = coordinates(norm);
        const auto* bytes = reinterpret_cast<const unsigned char*>(result.data());
        verify(!IsZero(norm) && CompMod(GF2XFromBytes(bytes,sizeof(Bits)),g,ext)==norm,
               "norm coordinate does not embed back into the original field");
        out.write(reinterpret_cast<const char*>(bytes),sizeof(Bits));
    }
    input >> std::ws;
    out.close();
    verify(input.eof() && bool(out),"invalid mask count or norm output");
}

// The minimum of the 1229 cyclic 64-bit windows is invariant under Frobenius.
// All matching keys are resolved by complete polynomial equality.
uint64_t orbit_key(const Bits& a) {
    uint64_t window=a[0], minimum=window;
    for (int j=1; j<n; ++j) {
        int k=j+63;
        if (k>=n) k-=n;
        window=(window>>1) | ((a[k/64]>>(k%64))<<63);
        minimum=std::min(minimum,window);
    }
    return minimum;
}

struct Query {
    short i,j;
    bool inv_i,inv_j;
};

struct Hit {
    Query row;
    int shift;
};

struct Orbits {
    const GF2XModulus& field;
    const CoordinateMap& normal;
    std::array<std::vector<GF2X>,2> roots;
    std::unordered_multimap<uint64_t,Query> table;

    GF2X value(Query r) const {
        const auto& a=roots[r.inv_i][r.i];
        return r.j<0 ? a : MulMod(a,roots[r.inv_j][r.j],field);
    }

    std::vector<Hit> matches(const GF2X& target,uint64_t key) const {
        std::vector<Hit> hits;
        auto range=table.equal_range(key);
        for (auto it=range.first; it!=range.second; ++it) {
            auto z=value(it->second);
            for (int j=0; j<n; ++j) {
                if (z==target) { hits.push_back({it->second,j}); break; }
                SqrMod(z,z,field);
            }
        }
        return hits;
    }

    void insert(Query r) {
        const auto z=value(r);
        const auto key=orbit_key(normal(z));
        verify(!IsOne(z) && matches(z,key).empty(),"duplicate or trivial signed Frobenius orbit");
        table.emplace(key,r);
    }

    Orbits(const GF2XModulus& h, const CoordinateMap& map, const ZZ& known, const char* coordinates)
        : field(h),normal(map) {
        std::ifstream in(coordinates,std::ios::binary);
        for (int i=0; i<places; ++i) {
            std::array<unsigned char,sizeof(Bits)> bytes;
            verify(bool(in.read(reinterpret_cast<char*>(bytes.data()),bytes.size())),"incomplete norms");
            const auto z=GF2XFromBytes(bytes.data(),bytes.size());
            verify(deg(z)<n && !IsZero(z),"invalid norm");
            roots[0].push_back(PowerMod(z,known,h));
            roots[1].push_back(InvMod(roots[0].back(),h));
        }
        verify(in.peek()==EOF,"trailing norm coordinates");
        table.reserve(2*places*places);
        for (short i=0; i<places; ++i) for (bool a : {false,true}) {
            insert({i,-1,a,false});
            for (short j=0; j<i; ++j) for (bool b : {false,true}) insert({i,j,a,b});
        }
        verify(table.size()==2109458,"incorrect signed query count");
        auto planted=value({2,1,true,true});
        for (int j=0; j<37; ++j) SqrMod(planted,planted,h);
        const auto hits=matches(planted,orbit_key(normal(planted)));
        verify(hits.size()==1 && hits[0].row.i==2 && hits[0].row.j==1 &&
               hits[0].row.inv_i && hits[0].row.inv_j && hits[0].shift==37,"planted match failed");
        std::cout << table.size() << " distinct signed orbits; inverse-pair control recovered at shift 37.\n";
    }
};

class FixedPowers {
    static constexpr int step=13, chunks=(width*8+step-1)/step;
    const GF2XModulus& field;
    std::vector<std::vector<GF2X>> powers;
public:
    FixedPowers(GF2X base,const GF2XModulus& h) : field(h),powers(chunks) {
        for (auto& row : powers) {
            row.resize(1<<step);
            set(row[0]);
            for (int j=1; j<(1<<step); ++j) row[j]=MulMod(row[j-1],base,h);
            for (int j=0; j<step; ++j) SqrMod(base,base,h);
        }
    }
    GF2X operator()(const Bytes& exponent) const {
        GF2X result(1);
        for (int j=0; j<chunks; ++j) {
            const int offset=j*step/8;
            uint32_t word=exponent[offset];
            if (offset+1<width) word |= uint32_t(exponent[offset+1])<<8;
            if (offset+2<width) word |= uint32_t(exponent[offset+2])<<16;
            const auto digit=(word>>(j*step%8)) & ((1<<step)-1);
            if (digit) MulMod(result,result,powers[j][digit],field);
        }
        return result;
    }
};

void compare(const Parameters& p, int argc,char** argv) {
    const GF2XModulus h(binary(p.field));
    verify(deg(h)==n,"invalid comparison field");
    std::vector<Bits> images(n);
    for (int j=0; j<n; ++j) images[j][j/64]=uint64_t(1)<<(j%64);
    const CoordinateMap normal(binary(p.period),h,images);
    const Orbits queries(h,normal,p.known,argv[2]);
    const FixedPowers powers(PowerMod(binary(p.anchor),p.known,h),h);
    const std::array<size_t,4> sizes{524800,349867,262144,1049600};
    for (int arg=3; arg<argc; ++arg) {
        const int bank=arg-3;
        std::ifstream in(argv[arg],std::ios::binary);
        std::vector<Bytes> logs(sizes[bank]);
        verify(bool(in.read(reinterpret_cast<char*>(logs.data()),logs.size()*width)) && in.peek()==EOF,
               "incomplete or oversized log catalogue");
        long checked=0, expected=0, unexpected=0;
        #pragma omp parallel for schedule(dynamic,128) reduction(+:checked,expected,unexpected)
        for (size_t i=0; i<logs.size(); ++i) {
            if (bank==3 && std::all_of(logs[i].begin(),logs[i].end(),[](auto x){return x==0;})) continue;
            const auto z=powers(logs[i]);
            for (const auto& hit : queries.matches(z,orbit_key(normal(z)))) {
                const auto& r=hit.row;
                if (bank==0 && i==416218 && r.i==1025 && r.j==-1 && !r.inv_i && hit.shift==0) ++expected;
                else ++unexpected;
            }
            ++checked;
        }
        verify(checked==long(bank==3 ? 937485 : sizes[bank]) && expected==(bank==0) && unexpected==0,
               "unexpected catalogue match or row count");
        std::cout << "Bank " << bank+1 << ": " << checked << " targets, " << expected
                  << " hits.\n" << std::flush;
    }
}
}

int main(int argc,char** argv) {
    try {
        const Parameters p;
        if (argc==4 && std::string(argv[1])=="norms") norms(p,argv[2],argv[3]);
        else if ((argc==6 || argc==7) && std::string(argv[1])=="compare") compare(p,argc,argv);
        else throw std::invalid_argument("norms MASKS COORDS or compare COORDS LINEARS CUBICS QUARTICS [REAL]");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
