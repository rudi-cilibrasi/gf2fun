// Classify every projectivity on a genuine Seroussi quintic whose compact
// residual repeats a root, has degree <4, or contains the target again.
#pragma once

namespace seroussi_tangencies {

Matrix compose(const Matrix& m, const Matrix& n) {
    return {m[0]*n[0]+m[1]*n[2], m[0]*n[1]+m[1]*n[3],
            m[2]*n[0]+m[3]*n[2], m[2]*n[1]+m[3]*n[3]};
}

bool projective_norm_one(Matrix m) {
    Matrix product{GF2E(1), GF2E(0), GF2E(0), GF2E(1)};
    for (int k=0; k<5; ++k) {
        product = compose(product,m);
        for (auto& a:m) a=frobenius(a,10);
    }
    return IsZero(product[1]) && IsZero(product[2]) && !IsZero(product[0]) && product[0]==product[3];
}

std::vector<GF2E> fixed_field_roots(GF2EX f, long degree) {
    if (IsZero(f)) throw std::logic_error("all projectivities are exceptional");
    if (deg(f)==0) return {};
    MakeMonic(f);
    GF2EX x; SetX(x);
    GF2EXModulus mod(f);
    GF2EX fixed=x%f;
    for (int i=0; i<degree; ++i) SqrMod(fixed,fixed,mod);
    const GF2EX simple=GCD(fixed+x,f);
    std::vector<GF2E> roots;
    if (deg(simple)>0)
        for (const auto& root:FindRoots(simple)) {
            if (frobenius(root,degree)!=root || !IsZero(eval(f,root)))
                throw std::logic_error("incorrect half-field root");
            roots.push_back(root);
        }
    if (long(roots.size())!=deg(simple)) throw std::logic_error("incomplete half-field roots");
    return roots;
}

// At u in F_q the coefficient Frobenius commutes with evaluation. The gcd
// of the resulting three projective-norm equations has degree at most 20.
std::pair<long,long> rational_contacts(const GF2EX& c, const GF2EX& d,
        const GF2E& s, const GF2E& b, const GF2E& trace, const GF2E& norm,
        const GF2EX& f0, const GF2EX& f1) {
    if (deg(GCD(c,d))!=0) throw std::logic_error("base point of the contact parameterization");
    using PolynomialMatrix=std::array<GF2EX,4>;
    PolynomialMatrix m={(s*trace+b)*c+s*d, s*norm*c+b*d, c, d};
    PolynomialMatrix acc={GF2EX(1),GF2EX(0),GF2EX(0),GF2EX(1)};
    for (int i=0; i<5; ++i) {
        acc={acc[0]*m[0]+acc[1]*m[2],acc[0]*m[1]+acc[1]*m[3],
             acc[2]*m[0]+acc[3]*m[2],acc[2]*m[1]+acc[3]*m[3]};
        if (i<4)
            for (auto& f:m)
                for (long j=0; j<=deg(f); ++j) SetCoeff(f,j,frobenius(coeff(f,j),10));
    }
    const auto g=GCD(GCD(acc[1],acc[2]),acc[0]+acc[3]);
    const auto points=fixed_field_roots(g,10);
    long split=0;
    for (const auto& u:points) {
        const GF2E cu=eval(c,u), du=eval(d,u);
        const Matrix f={(s*trace+b)*cu+s*du,s*norm*cu+b*du,cu,du};
        if (!projective_norm_one(f)) throw std::logic_error("rational-contact norm mismatch");
        const GF2EX compact=cu*f0+du*f1;
        if (long(fixed_field_roots(compact,50).size())==deg(compact)) ++split;
    }
    return {points.size(),split};
}

int check() {
    long total=0, singular=0, singular_pencils=0, affine_pencils=0, doubled=0, doubled_pencils=0;
    std::map<long,long> distribution;
    long source_rational=0, source_split=0, compact_rational=0, compact_split=0;
    ZZ mask;
    while (std::cin>>mask) {
        const GF2X binary=from_integer(mask);
        if (deg(binary)!=100 || !IterIrredTest(binary)) throw std::invalid_argument("invalid target mask");
        GF2E::init(binary);
        const QuadraticTarget t(100);
        const GF2E beta=eval(t.h0,t.alpha)/eval(t.h1,t.alpha);
        // Write h(alpha)=s*alpha+b.  Its conjugate determines the same scalars.
        const GF2E trace=coeff(t.quadratic,1), norm=ConstTerm(t.quadratic);
        const GF2E s=(beta+frobenius(beta,50))/trace, b=beta+s*t.alpha;
        if (IsZero(s) || frobenius(s,50)!=s || frobenius(b,50)!=b)
            throw std::logic_error("degenerate target pair");
        auto matrix=[&](const GF2E& c,const GF2E& d) {
            return Matrix{(s*trace+b)*c+s*d, s*norm*c+b*d, c, d};
        };
        auto compact=[&](const GF2E& c,const GF2E& d) {
            const auto [a,b0,c0,d0]=matrix(c,d);
            if (IsZero(a*d0+b0*c0) || (a*t.alpha+b0)/(c0*t.alpha+d0)!=beta)
                throw std::logic_error("invalid family member");
            const GF2EX numerator=t.h0*linear(c0,d0)+t.h1*linear(a,b0);
            GF2EX f,rem;
            DivRem(f,rem,numerator,t.quadratic);
            if (!IsZero(rem)) throw std::logic_error("quadratic target absent");
            return f;
        };
        const auto f0=compact(GF2E(1),GF2E(0)), f1=compact(GF2E(0),GF2E(1));
        if (deg(f0)!=4 || deg(f1)!=3) throw std::logic_error("unexpected residual degree");
        if (projective_norm_one(matrix(GF2E(0),GF2E(1)))) ++affine_pencils;
        GF2EX x; SetX(x);
        // F(u)=u for a rational source point; f_c,d(u)=0 for a compact root.
        const auto source=rational_contacts((s+1)*x+b, sqr(x)+(s*trace+b)*x+s*norm,
                                             s,b,trace,norm,f0,f1);
        const auto compact_points=rational_contacts(f1,f0,s,b,trace,norm,f0,f1);
        source_rational+=source.first; source_split+=source.second;
        compact_rational+=compact_points.first; compact_split+=compact_points.second;
        auto coefficient=[&](long j) {return linear(coeff(f1,j),coeff(f0,j));};
        // f0+V*f1 = A4*Y^4+...+A0.  Its derivative is A3*Y^2+A1.
        const auto a0=coefficient(0),a1=coefficient(1),a2=coefficient(2);
        const auto a3=coefficient(3),a4=coefficient(4);
        const GF2EX discriminant=a4*sqr(a1)+a3*a2*a1+sqr(a3)*a0;
        const auto critical=fixed_field_roots(discriminant,50);
        const bool infinity_repeats=(deg(GCD(f1,diff(f1)))>0);
        distribution[critical.size()+infinity_repeats]++;
        for (const auto& v:critical) {
            ++singular;
            const auto f=f0+v*f1;
            if (deg(GCD(f,diff(f)))==0) throw std::logic_error("spurious discriminant root");
            if (projective_norm_one(matrix(GF2E(1),v))) ++singular_pencils;
        }
        if (infinity_repeats) {
            ++singular;
            if (projective_norm_one(matrix(GF2E(0),GF2E(1)))) ++singular_pencils;
        }
        // Q divides the remaining cofactor iff both coefficients modulo Q vanish.
        const long earlier=doubled;
        const GF2EX r0=f0%t.quadratic, r1=f1%t.quadratic;
        if (IsZero(r1)) {
            if (IsZero(r0)) throw std::logic_error("the target always repeats");
            ++doubled;
            if (projective_norm_one(matrix(GF2E(0),GF2E(1)))) ++doubled_pencils;
        } else {
            const int i=deg(r1);
            const GF2E v=coeff(r0,i)/coeff(r1,i);
            if (IsZero(r0+v*r1)) {
                ++doubled;
                if (projective_norm_one(matrix(GF2E(1),v))) ++doubled_pencils;
            }
        }
        if (doubled-earlier != long(norm==trace))
            throw std::logic_error("repeated-target norm criterion disagrees with direct division");
        total++;
    }
    std::cout<<total<<' '<<singular<<' '<<singular_pencils<<' '<<affine_pencils
             <<' '<<doubled<<' '<<doubled_pencils<<'\n';
    std::cout<<source_rational<<' '<<source_split<<' '<<compact_rational<<' '<<compact_split<<'\n';
    for (auto [n,c]:distribution) std::cout<<n<<' '<<c<<'\n';
    return 0;
}
} // namespace seroussi_tangencies
