// Original-field power checks and native binary pencil replay.
// The Python driver verifies the complete factor-base exponents and supplies decimal masks.
#define DEGREE_1229_DYADIC_LIBRARY
#include "degree_1229_dyadic.cpp"
#include <set>

namespace {
void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

ZZ integer() {
    ZZ value;
    require(bool(std::cin >> value) && value >= 0, "invalid integer");
    return value;
}

GF2X polynomial() { return from_integer(integer()); }

std::vector<GF2X> conjugates(GF2X root, const GF2XModulus& field) {
    std::vector<GF2X> result;
    for (long j=0; j<1229; ++j) {
        result.push_back(root);
        SqrMod(root,root,field);
    }
    require(root==result.front(),"invalid Frobenius period");
    return result;
}

GF2X pencil_quotient(const GF2X& parent, long index, const GF2XModulus& field,
                     std::set<ZZ>& support) {
    require(deg(parent)==640 && IterIrredTest(parent) && index>0,"invalid pencil parent or index");
    GF2E::init(parent);
    GF2EX y; SetX(y);
    QuadraticTarget target(to_GF2E(GF2X(1,1)),320,power(y,3)+sqr(y),
                           power(y,5)+power(y,4)+sqr(y)+y+1);
    Matrix matrix;
    require(find_pencil(target,index-1,1,true,matrix)==index,"invalid native pencil");
    const auto edges=expand(target,matrix);
    GF2X source(0,1), compact(0,1);
    long a=0,b=0;
    for (const auto& [mask,weight]:edges) {
        require(NumBits(mask)==321 && weight[0]+weight[1]==1 && support.insert(mask).second,
                "unexpected degree, multiplicity or repeated child");
        GF2X& product=weight[0]?source:compact;
        MulMod(product,product,from_integer(mask),field);
        a+=weight[0]; b+=weight[1];
    }
    require(a==1025 && b==4,"incorrect pencil profile");
    const auto quotient=MulMod(source,InvMod(PowerMod(compact,1024,field),field.f),field);
    const auto correction=PowerMod(from_integer(ZZ(55)),320L*1024,field);
    require(MulMod(quotient,correction,field)==PowerMod(parent,1024,field),
            "individual native pencil failed in the original field");
    return quotient;
}

void verify() {
    const GF2X f=polynomial(), original=polynomial(), x(1,1);
    require(deg(f)==1229 && deg(original)==1229 && IterIrredTest(f) && IterIrredTest(original),
            "invalid field modulus");
    GF2XModulus native(f), old(original);
    const auto generator=InvMod(x,f)+1, old_t=InvMod(x+1,original);
    GF2XArgument evaluation;
    build(evaluation,old_t,old,36);
    require(IsZero(CompMod(f,evaluation,old)) && CompMod(generator,evaluation,old)==x,
            "incorrect native coordinate conversion");
    std::vector<ZZ> projections;
    for (int i=0; i<4; ++i) projections.push_back(integer());
    std::set<ZZ> support,individuals;
    for (int root_index=0; root_index<2; ++root_index) {
        const auto root=polynomial(), old_root=polynomial();
        require(CompMod(root,evaluation,old)==old_root,"incorrect sparse root orientation");
        for (const auto& e:projections)
            require(!IsOne(PowerMod(old_root,e,old)),"sparse root fails a known prime test");
        const auto powers=conjugates(root,native), old_powers=conjugates(old_root,old);
        long count=conv<long>(integer());
        for (long i=0; i<count; ++i) {
            long j=conv<long>(integer());
            const auto prime=polynomial(), u=polynomial(), v=polynomial();
            const ZZ exponent=integer();
            require(j>=0 && j<1229 && deg(prime)>0 && deg(prime)<=1200 && deg(prime)%20==0 &&
                    IterIrredTest(prime) && individuals.insert(as_integer(prime)).second,
                    "invalid or repeated single place");
            const auto multiplier=PowerMod(generator,exponent,native);
            require(MulMod(multiplier,v,native)==u && MulMod(multiplier,prime,native)==powers[j],
                    "native single-place power check failed");
            const auto image=CompMod(prime,evaluation,old);
            require(MulMod(PowerXMod(exponent,old),image,old)==old_powers[j],
                    "original generator field power check failed");
            for (const auto& e:projections)
                require(!IsOne(PowerMod(image,e,old)),"single place fails a known prime test");
        }
        for (long shift=0; shift<2; ++shift) {
            const auto p=polynomial(), d=polynomial();
            long ip=conv<long>(integer()), id=conv<long>(integer());
            GF2X target=shift?MulMod(root,InvMod(x,f),native):root;
            require(MulMod(target,d,native)==p,"balanced fraction failed");
            auto a=pencil_quotient(p,ip,native,support), b=pencil_quotient(d,id,native,support);
            require(MulMod(PowerMod(target,1024,native),b,native)==a,"signed whole-root product failed");
        }
    }
    std::cin>>std::ws;
    require(std::cin.eof() && support.size()==8232,"unexpected trailing data or dyadic profile");
    std::cout<<"Verified "<<individuals.size()<<" individual native places in both fields and "
             <<support.size()<<" distinct relative-degree-16 pencil children.\n";
}
}

int main() {
    try { verify(); }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
