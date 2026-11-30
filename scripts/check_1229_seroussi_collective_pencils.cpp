// Replay the two degree-44 projective envelopes. Build with C++17, NTL and GMP.
#define HEIGHT_TWO_PLACE_HALVES_LIBRARY
#include "check_1229_height_two_place_halves.cpp"
#include <fstream>

namespace {
using Point = std::pair<GF2E, GF2E>;
using Entries = std::array<GF2E, 4>;
using Forms = std::array<GF2EX, 4>;

void require(bool assertion, const char* message) {
    if (!assertion) throw std::logic_error(message);
}

Point apply_matrix(const Matrix& m, const Point& point) {
    const auto& [x,y] = point;
    return {m[0]*x+m[1]*y, m[2]*x+m[3]*y};
}

Matrix twist_matrix(Matrix m, long shift) {
    for (auto& z : m) z = frobenius(z,shift);
    return m;
}

bool in_subfield(const Point& p, long bits) {
    return frobenius(p.first,bits)*p.second == p.first*frobenius(p.second,bits);
}

bool same_envelope(const Matrix& g, const Matrix& h) {
    const auto& [a,b,c,d] = g;
    const auto& [e,f,k,l] = h;
    const Matrix quotient{a*l+b*k,a*f+b*e,c*l+d*k,c*f+d*e};
    const auto first = std::find_if(quotient.begin(),quotient.end(),[](auto z){return !IsZero(z);});
    require(first!=quotient.end(),"singular envelope comparison");
    return std::all_of(quotient.begin(),quotient.end(),[&](auto z){return in_subfield({z,*first},20);});
}

struct Incidence {
    int rank;
    bool nonsingular;
};

Incidence hermitian(const Point& u, const Point& v, const GF2E& omega) {
    const auto& [a,b] = u;
    const auto& [c,d] = v;
    std::array<Entries,4> m;
    m[0] = {a*c, a*d+b*c, omega*a*d+frobenius(omega,10)*b*c, b*d};
    for (int i=1;i<4;++i)
        for (int j=0;j<4;++j) m[i][j]=frobenius(m[i-1][j],10);

    std::vector<int> pivots;
    int free_column=-1;
    for (int j=0;j<4;++j) {
        int row=pivots.size(), k=row;
        while (k<4 && IsZero(m[k][j])) ++k;
        if (k==4) { free_column=j; continue; }
        std::swap(m[k],m[row]);
        const auto scale=inv(m[row][j]);
        for (auto& z : m[row]) z*=scale;
        for (int i=0;i<4;++i) if (i!=row) {
            const auto factor=m[i][j];
            for (int r=0;r<4;++r) m[i][r]+=factor*m[row][r];
        }
        pivots.push_back(j);
    }
    if (pivots.size()==4) return {4,false};
    require(pivots.size()==3,"unexpected Hermitian kernel dimension");
    Entries coeffs;
    set(coeffs[free_column]);
    for (int i=0;i<3;++i) coeffs[pivots[i]]=m[i][free_column];
    for (const auto& z : coeffs) require(frobenius(z,10)==z,"nonreal Hermitian coefficients");
    const auto off=coeffs[1]+omega*coeffs[2];
    return {3,!IsZero(coeffs[0]*coeffs[3]+off*frobenius(off,10))};
}

GF2EX twist_poly(GF2EX f, int bits) {
    for (long j=0;j<=deg(f);++j) SetCoeff(f,j,frobenius(coeff(f,j),bits));
    return f;
}

GF2EX moore_determinant(const Forms& polynomials) {
    std::array<Forms,4> rows;
    rows[0]=polynomials;
    for (int i=1;i<4;++i)
        for (int j=0;j<4;++j) rows[i][j]=twist_poly(rows[i-1][j],20);
    GF2EX result;
    std::array<int,4> perm{0,1,2,3};
    do {
        GF2EX term;
        set(term);
        for (int i=0;i<4;++i) term*=rows[i][perm[i]];
        result+=term;
    } while (std::next_permutation(perm.begin(),perm.end()));
    return result;
}

// Find all roots over the indicated field, retaining a homogeneous point at infinity.
std::vector<Point> subfield_roots(GF2EX form, int degree, int bits) {
    require(!IsZero(form) && deg(form)<=degree,"invalid homogeneous eliminant");
    std::vector<Point> points;
    if (deg(form)<degree) points.emplace_back(GF2E(1),GF2E(0));
    if (deg(form)==0) return points;
    MakeMonic(form);
    GF2EXModulus modulus(form);
    GF2EX x;
    SetX(x);
    GF2EX fixed=x%form;
    for (int j=0;j<bits;++j) SqrMod(fixed,fixed,modulus);
    const auto common=GCD(form,fixed+x);
    if (deg(common)>0) {
        const auto roots=FindRoots(common);
        require(roots.length()==deg(common),"missing finite eliminant root");
        for (const auto& t : roots) points.emplace_back(t,GF2E(1));
    }
    return points;
}

struct Parametrization {
    GF2EX un, ud, vn, vd;

    Parametrization(const Matrix& compact, const Matrix& source, const PlaceHalving& model) {
        // t=source^{-1}(z), U=compact(R(t)), V=compact^(q)(t).
        const auto n=linear(source[3],source[1]), d=linear(source[2],source[0]);
        const auto rn=ConstTerm(model.numerator)*sqr(d);
        const auto rd=sqr(n)+n*d+ConstTerm(model.denominator)*sqr(d);
        un=compact[0]*rn+compact[1]*rd;
        ud=compact[2]*rn+compact[3]*rd;
        const auto q=twist_matrix(compact,10);
        vn=q[0]*n+q[1]*d;
        vd=q[2]*n+q[3]*d;
        require(IsOne(GCD(un,ud)) && IsOne(GCD(vn,vd)) &&
                std::max(deg(un),deg(ud))==2 && std::max(deg(vn),deg(vd))==1,
                "degenerate parametrization");
    }

    std::vector<Point> rational_images(int bits) const {
        return subfield_roots(un*twist_poly(ud,bits)+ud*twist_poly(un,bits),4,bits);
    }

    long check_sources(bool v_is_parameter, const GF2E& omega) const {
        const auto det=moore_determinant({un*vn,un*vd,ud*vn,ud*vd});
        require(IsZero(det)==v_is_parameter,"unexpected identically zero Moore determinant");
        std::vector<Point> candidates;
        if (v_is_parameter) {
            require(IsZero(ConstTerm(vn)) && deg(vd)==0 && LeadCoeff(vn)==ConstTerm(vd),
                    "wrong identity parametrization");
            // When V=z is rational, nonsingularity also forces U to be rational.
            candidates=rational_images(20);
            require(rational_images(40).empty(),"two compact polynomials can share a geometric root");
        } else {
            candidates=subfield_roots(det,12,20);
        }
        for (const auto& [z,w] : candidates) {
            const Point u=IsZero(w) ? Point{coeff(un,2),coeff(ud,2)} : Point{eval(un,z),eval(ud,z)};
            const Point v=IsZero(w) ? Point{coeff(vn,1),coeff(vd,1)} : Point{eval(vn,z),eval(vd,z)};
            require(!hermitian(u,v,omega).nonsingular,"compact meets a source point");
        }
        return candidates.size();
    }
};

// Reconstruct the unique pencil through the calibrated B_2 pole without scanning
// the whole field again. The published pole census identifies its minimal polynomial.
Matrix quadratic_pole(const QuadraticTarget& target, const PlaceHalving& model,
                      const FixedFieldImages& images) {
    GF2EX small;
    constexpr long mask=0x1cafaa;
    for (const auto& [encoded,digit] : model.encodings)
        for (int j=0;j<3;++j) if (((mask>>(10*j))&1023)==digit)
            SetCoeff(small,j,to_GF2E(from_integer(encoded)));
    const auto poles=FindRoots(small);
    require(poles.length()==2 && frobenius(poles[0],10)==poles[1],"wrong quadratic poles");
    const auto alpha=target.alpha, gamma=frobenius(alpha,430);
    const auto beta=eval(model.numerator,alpha)/eval(model.denominator,alpha);
    std::vector<Matrix> found;
    for (const auto& t : poles) {
        const auto u=inv(beta+t), v=frobenius(inv(gamma+t),10);
        const auto k=(u+frobenius(u,220))/(v+frobenius(v,220)), ik=inv(k);
        GF2E a, y(1), w(1), wb(1);
        for (int j=0;j<=440 && IsZero(a);++j) {
            if (!IsZero(y)) {
                GF2E z=y;
                for (int i=0;i<22;++i) { a+=z; z=frobenius(z,10)*ik; }
                if (z!=y) { clear(a); break; }
            }
            w*=alpha;
            wb*=target.conjugate;
            y=w+wb;
        }
        if (IsZero(a)) continue;
        const auto aq=frobenius(a,10);
        require(aq==a*k,"incorrect multiplicative lift");
        GF2E b;
        if (!images.q_difference.solve(rep(a*u+aq*v),b)) continue;
        found.push_back({b,a+b*t,GF2E(1),t});
    }
    require(found.size()==1,"incorrect number of admissible poles");
    return found.front();
}

void export_masks(const PlaceHalving& model, const QuadraticTarget& target, const Matrix& matrix,
                  const ZZ& parent, const char* path) {
    GF2EX residual;
    require(target.split_residual(matrix,residual) && deg(residual)==1,"incorrect compact");
    std::vector<ZZ> high, quadratic, compact;
    for (const auto& [sign,root] : model.children(matrix,residual)) {
        int degree=1;
        GF2E conjugate=frobenius(root,10);
        while (conjugate!=root && degree<22) {
            conjugate=frobenius(conjugate,10);
            ++degree;
        }
        require(conjugate==root && (degree==22 || degree==2),"unexpected place degree");
        auto& masks = sign<0 ? compact : (degree==2 ? quadratic : high);
        masks.push_back(model.relative_norm(root,degree));
    }
    require(high.size()==1024 && quadratic==std::vector<ZZ>{ZZ(0x1cafaa)} &&
            compact.size()==1,"incorrect signed masks");
    std::sort(high.begin(), high.end());
    std::ofstream out(path);
    out << parent << '\n';
    for (const auto& mask : high) out << mask << '\n';
    out << quadratic.front() << '\n' << compact.front() << '\n';
    out.close();
    require(bool(out),"cannot write masks");
}

void check(long degree, const ZZ& absolute, const ZZ& packed, const char* masks) {
    const auto f=from_integer(absolute);
    require(degree==44 && deg(f)==440 && IterIrredTest(f),"wrong absolute parent");
    GF2E::init(f);
    FrobeniusMaps maps({10,20,40,220,430});
    batch_frobenius=&maps;
    const PlaceHalving model(packed,degree);
    const GF2E alpha=to_GF2E(GF2X(1,1));
    const QuadraticTarget target(alpha,220,model.numerator,model.denominator);
    const FixedFieldImages images(target,true);
    std::array<Matrix,2> bases;
    bases[0]=quadratic_pole(target,model,images);
    if (masks) {
        export_masks(model,target,bases[0],packed,masks);
        batch_frobenius=nullptr;
        return;
    }
    require(find_pencil(target,0,128,true,bases[1],&images)==3,"wrong original halving pencil");
    std::vector<GF2E> markers{alpha};
    std::vector<ZZ> compact_places;
    for (const auto& g : bases) {
        GF2EX residual;
        require(target.split_residual(g,residual) && deg(residual)==1,"incorrect compact");
        const auto d=ConstTerm(residual)/LeadCoeff(residual);
        compact_places.push_back(model.relative_norm(d,22));
        markers.push_back(d);
    }
    require(compact_places[0]!=compact_places[1],"same normalized compact place");
    const auto omega=power(alpha,(power2_ZZ(440)-1)/(power2_ZZ(20)-1));
    require(frobenius(omega,20)==omega && frobenius(omega,10)!=omega,"wrong Hermitian basis");
    for (int i=0;i<2;++i) {
        Matrix g=bases[i];
        for (int j=0;j<22;++j,g=twist_matrix(g,10)) {
            const auto gq=twist_matrix(g,10);
            for (int k=0;k<2;++k)
                require(same_envelope(g,bases[k])==(j==0 && k==i),"duplicate envelope");
            for (int k=0;k<3;++k) {
                const auto& t=markers[k];
                require(!in_subfield(apply_matrix(g,{t,GF2E(1)}),20),"marker is a source point");
                const auto u=apply_matrix(g,{ConstTerm(model.numerator),sqr(t)+t+ConstTerm(model.denominator)});
                const auto v=apply_matrix(gq,{t,GF2E(1)});
                const bool original=j==0 && (k==0 || k==i+1);
                const auto incidence=hermitian(u,v,omega);
                require(incidence.rank==(original ? 3 : 4) && incidence.nonsingular==original,
                        "unexpected marker incidence");
            }
        }
    }
    std::array<std::array<long,2>,2> candidates{};
    for (int i=0;i<2;++i) for (int k=0;k<2;++k) {
        Matrix g=bases[k];
        for (int j=0;j<22;++j,g=twist_matrix(g,10))
            candidates[i][k]+=Parametrization(bases[i],g,model).check_sources(i==k && j==1,omega);
    }
    require(candidates==std::array<std::array<long,2>,2>{{{10,0},{0,0}}},"incorrect source candidates");
    batch_frobenius=nullptr;
    std::cout<<"44 distinct envelopes; 2,147,485,696 circle rows modulo coefficient conjugacy.\n"
             <<"All 88 source-compact comparisons are disjoint; ten candidates give singular forms.\n"
             <<"Compacts in an individual envelope are pairwise coprime. "
             <<"The target column equals the sum of the two private degree-22 columns.\n";
}
}

int main(int argc, char** argv) {
    try {
        long degree;
        ZZ absolute, packed;
        if (!(std::cin>>degree>>absolute>>packed)) throw std::runtime_error("expected degree and two parent masks");
        if (argc!=1 && (argc!=3 || std::string(argv[1])!="--export-masks"))
            throw std::runtime_error("expected optional --export-masks PATH");
        check(degree,absolute,packed,argc==3 ? argv[2] : nullptr);
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
