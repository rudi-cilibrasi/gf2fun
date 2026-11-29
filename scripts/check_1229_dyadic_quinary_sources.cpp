// Degree-halving where the coefficient half field meets F_1024 in F_4.
// Input: the common degree-1229 modulus, then binary irreducible parents.
#define main ordinary_dyadic_main
#include "degree_1229_dyadic.cpp"
#undef main

GF2X dilate_five(const GF2X& p) {
    GF2X z;
    for (long i=0; i<=deg(p); ++i)
        if (IsOne(coeff(p,i))) SetCoeff(z,5*i);
    return z;
}

void record_factor(Edges& edges, const GF2E& root, const GF2XModulus& field,
                   long orbit_degree, long side) {
    GF2X minimal=MinPolyMod(rep(root),field,orbit_degree);
    if (deg(minimal)<=0 || orbit_degree%deg(minimal))
        throw std::logic_error("incorrect binary orbit degree");
    edges[as_integer(minimal)][side]+=orbit_degree/deg(minimal);
}

Edges quinary_pencil(const GF2X& parent, long& line) {
    const long d=deg(parent),m=d/2;
    if (d<16 || (d&(d-1)) || !IterIrredTest(parent))
        throw std::logic_error("expected an irreducible parent of two-power degree");
    GF2E::init(parent);
    GF2XModulus native(parent);
    QuadraticTarget target(d);
    Matrix matrix;
    line=find_pencil(target,0,10000,false,matrix);
    if (!line) throw std::logic_error("no split pencil");
    GF2EX residual;
    if (!target.split_residual(matrix,residual) || deg(residual)!=4)
        throw std::logic_error("expected a split compact quartic");
    Edges edges;
    auto roots=FindRoots(residual);
    if (roots.length()!=4) throw std::logic_error("expected four compact roots");
    for (const auto& t:roots) {
        if (frobenius(t,m)!=t || !IsZero(eval(residual,t)))
            throw std::logic_error("invalid compact root");
        record_factor(edges,t,native,m,1);
    }

    // E=F_(2^m)(eta^(1/5)).  The map from the fixed half field to E
    // sends eta to the fifth power of the chosen binary polynomial variable.
    GF2E step=target.alpha+target.conjugate,eta;
    GF2X defining;
    const ZZ fifth=(power2_ZZ(m)-1)/5;
    for (long k=0; k<1000; ++k) {
        eta=step+to_GF2E(k&1);
        if (!IsZero(eta) && !IsOne(power(eta,fifth))) {
            auto rho=MinPolyMod(rep(eta),native,m);
            if (deg(rho)==m) {
                defining=dilate_five(rho);
                if (!IterIrredTest(defining)) throw std::logic_error("invalid Kummer field");
                break;
            }
        }
        if (k&1) step*=target.alpha+target.conjugate;
    }
    if (deg(defining)!=5*m) throw std::logic_error("no Kummer basis");
    LinearImage solver(d);
    GF2E y(1);
    for (long i=0; i<m; ++i,y*=eta) {
        if (!solver.insert(rep(y),GF2X(i,1))) throw std::logic_error("incorrect half-field basis");
    }
    std::array<GF2X,4> converted;
    for (unsigned j=0; j<4; ++j) {
        GF2E preimage;
        if (!solver.solve(rep(matrix[j]),preimage)) throw std::logic_error("matrix outside the half field");
        converted[j]=dilate_five(rep(preimage));
    }
    GF2E::init(defining);
    GF2XModulus ambient(defining);
    GF2E a=to_GF2E(converted[0]),b=to_GF2E(converted[1]);
    GF2E c=to_GF2E(converted[2]),e=to_GF2E(converted[3]);
    auto preimage=[&](const GF2E& slope,long length) {
        auto denominator=a+slope*c;
        if (!IsZero(denominator))
            record_factor(edges,(b+slope*e)/denominator,ambient,m*length,0);
    };
    preimage(GF2E(0),1);
    if (!IsZero(c)) record_factor(edges,e/c,ambient,m,0);
    auto generator=scalar_generator(5*m);
    std::array<bool,1023> visited{};
    long step_exp=1;
    for (long i=0;i<m;++i) step_exp=(2*step_exp)%1023;
    for (long i=0;i<1023;++i) {
        if (visited[i]) continue;
        long j=i,length=0;
        do {
            visited[j]=true;
            ++length;
            j=(j*step_exp)%1023;
        } while(j!=i);
        if (length!=1 && length!=5) throw std::logic_error("incorrect constant-field orbit length");
        preimage(power(generator,i),length);
    }
    return edges;
}

int main() {
    ZZ f,p;
    if (!(std::cin>>f)) return 2;
    GF2XModulus common(from_integer(f));
    if (deg(common.f)!=1229) return 2;
    while (std::cin>>p) {
        GF2X parent=from_integer(p);
        long line;
        Edges edges;
        if (deg(parent)%20==0) {
            if (!IterIrredTest(parent)) throw std::logic_error("reducible ordinary parent");
            GF2E::init(parent);
            QuadraticTarget target(deg(parent));
            Matrix matrix;
            line=find_pencil(target,0,10000,true,matrix);
            if (!line) throw std::logic_error("no ordinary split pencil");
            edges=expand(target,matrix);
        } else {
            edges=quinary_pencil(parent,line);
        }
        verify_field_identity(parent,edges,common);
        for (const auto& [child,multiplicities]:edges)
            std::cout<<p<<' '<<line<<' '<<child<<' '<<multiplicities[0]<<' '<<multiplicities[1]<<'\n';
    }
}
