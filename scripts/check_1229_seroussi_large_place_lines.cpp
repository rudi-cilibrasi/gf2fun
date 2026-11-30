// Certify one height-two halving without expanding its 1025 coefficient norms.
// Input: relative degree, absolute binary mask, packed relative polynomial.
#define HEIGHT_TWO_PLACE_HALVES_LIBRARY
#include "check_1229_height_two_place_halves.cpp"

namespace {
std::vector<long> maximal_shifts(long m) {
    std::vector<long> shifts;
    long remaining=m;
    for (long ell=2;ell<=remaining;++ell) {
        if (remaining%ell) continue;
        do { remaining/=ell; } while (remaining%ell==0);
        shifts.push_back(10*(m/ell));
    }
    return shifts;
}

long verify_line(const PlaceHalving& model,const GF2E& root,long degree,Matrix& line,
                 GF2EX& residual,const FixedFieldImages* images=nullptr) {
    const long m=degree/2;
    QuadraticTarget target(root,10*m,model.numerator,model.denominator);
    const long index=find_pencil(target,0,128,true,line,images);
    if (!index || root==target.conjugate || !target.split_residual(line,residual) || deg(residual)!=1)
        throw std::runtime_error("missing split line or compact cofactor");
    const auto &[a,b,c,d]=line;
    const auto compact=ConstTerm(residual)/LeadCoeff(residual);
    for (const auto &v:line)
        if (frobenius(v,10*m)!=v) throw std::runtime_error("line coefficient outside the half field");
    if (frobenius(compact,10*m)!=compact || IsZero(c) || a*frobenius(c,10)==c*frobenius(a,10))
        throw std::runtime_error("compact outside the half field or source at infinity");

    // For every maximal proper subfield check all of the source slopes
    // simultaneously. A finite slope t descends iff u+vt+wt² vanishes.
    for (long power:maximal_shifts(m)) {
        const auto aa=frobenius(a,power), bb=frobenius(b,power);
        const auto cc=frobenius(c,power), dd=frobenius(d,power);
        const auto u=b*aa+bb*a, v=b*cc+d*aa+bb*c+dd*a, w=d*cc+dd*c;
        if (IsZero(u) || IsZero(w) || frobenius(compact,power)==compact)
            throw std::runtime_error("a source endpoint or the compact lies in a proper subfield");
        LinearImage slopes(GF2E::degree());
        GF2E slope(1),solution;
        for (int j=0;j<10;++j,slope*=model.scalar)
            slopes.insert(rep(slope*(v+w*slope)),rep(slope));
        if (slopes.solve(rep(u),solution)) throw std::runtime_error("a source lies in a proper subfield");
    }
    return index;
}

void certify(bool second) {
    long degree;
    ZZ absolute,relative;
    if (!(std::cin>>degree>>absolute>>relative) || degree<4 || degree%2 ||
        (second && degree%4) || relative>>(10*degree)!=1)
        throw std::invalid_argument("invalid height-two place");
    const GF2X polynomial=from_integer(absolute);
    if (deg(polynomial)!=10*degree || !IterIrredTest(polynomial))
        throw std::runtime_error("incorrect absolute irreducible");
    GF2E::init(polynomial);
    const long m=degree/2;
    std::vector<long> shifts=maximal_shifts(m);
    if (second) {
        const auto child_shifts=maximal_shifts(m/2);
        shifts.insert(shifts.end(),child_shifts.begin(),child_shifts.end());
    }
    for (long n : {10*degree,10*m,5*m,10*degree-10,10*m-10})
        shifts.push_back(n);
    FrobeniusMaps maps(shifts);
    batch_frobenius=&maps;
    const PlaceHalving model(relative,degree);
    Matrix line;
    GF2EX residual;
    long index=verify_line(model,to_GF2E(GF2X(1,1)),degree,line,residual);
    std::cout<<degree<<" "<<index<<" 1025 1 "<<m<<"\n";
    if (second) {
        const auto children=model.children(line,residual);
        if (children.size()!=1026) throw std::runtime_error("incorrect first-level count");
        QuadraticTarget first(children.front().second,5*m,model.numerator,model.denominator);
        FixedFieldImages images(first);
        for (const auto& child:children) {
            const auto child_index=verify_line(model,child.second,m,line,residual,&images);
            std::cout<<m<<" "<<child_index<<" 1025 1 "<<m/2<<"\n";
        }
    }
    batch_frobenius=nullptr;
}
}

int main(int argc,char** argv) {
    if (argc>2 || (argc==2 && std::string(argv[1])!="--second")) return 2;
    try { certify(argc==2); }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
