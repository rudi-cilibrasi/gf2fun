// Reconstruct both private degree-22 places and halve each signed high-degree factor.
// Build with C++17, -O3 -march=native, NTL and GMP.
#define main collective_pencils_main
#include "check_1229_seroussi_collective_pencils.cpp"
#undef main

namespace {
int halve_tens(const PlaceHalving& model,const QuadraticTarget& target,const Matrix& line) {
    GF2EX residual;
    require(target.split_residual(line,residual) && deg(residual)==1,"invalid degree-twenty pencil");
    const auto children=model.children(line,residual);
    require(children.size()==1026,"unexpected finite degree-ten source count");
    const QuadraticTarget first(children.front().second,50,model.numerator,model.denominator);
    const FixedFieldImages shared(first,true);
    for (const auto& [sign,point] : children) {
        require(frobenius(point,100)==point && frobenius(point,50)!=point && frobenius(point,20)!=point,
                "unexpected degree of child of twenty");
        const QuadraticTarget child(point,50,model.numerator,model.denominator);
        Matrix g;
        long index=find_pencil(child,0,8,true,g,&shared);
        if (!index) index=find_pencil(child,8,120,true,g,&shared);
        GF2EX compact;
        require(index>0 && child.split_residual(g,compact) && deg(compact)==1,"degree-ten elimination failed");
        for (const auto& c : g) require(frobenius(c,50)==c,"incorrect quintic coefficient");
        require(frobenius(ConstTerm(compact)/LeadCoeff(compact),50)==ConstTerm(compact)/LeadCoeff(compact),
                "compact outside the quintic field");
    }
    return children.size();
}
void certify_parent(long degree,const ZZ& absolute,const ZZ& packed,bool private_places) {
    const auto f=from_integer(absolute);
    require(deg(f)==10*degree && IterIrredTest(f),"incorrect absolute polynomial");
    GF2E::init(f);
    FrobeniusMaps maps({10,20,5*degree,10*degree-10});
    batch_frobenius=&maps;
    const PlaceHalving model(packed,degree);
    const QuadraticTarget target(to_GF2E(GF2X(1,1)),5*degree,model.numerator,model.denominator);
    const FixedFieldImages images(target,true);
    auto compact=[&](const Matrix& line) {
        GF2EX residual;
        require(target.split_residual(line,residual) && deg(residual)==1,"missing linear compact");
        const auto point=ConstTerm(residual)/LeadCoeff(residual);
        require(frobenius(point,5*degree)==point,"compact outside the half field");
        return model.relative_norm(point,degree/2);
    };
    Matrix ordinary;
    const auto index=find_pencil(target,0,128,true,ordinary,&images);
    require(index>0,"no ordinary halving pencil");
    if (private_places) {
        require(degree==44 && index==3,"incorrect parent of the private compacts");
        std::cout << compact(quadratic_pole(target,model,images)) << ' ' << compact(ordinary) << '\n';
    } else {
        require(degree>=10 && degree<=20 && degree%2==0,"unexpected second-level degree");
        for (const auto& a : ordinary)
            require(frobenius(a,5*degree)==a,"source outside the half field");
        const int nested=degree==20 ? halve_tens(model,target,ordinary) : 0;
        std::cout << nested << ' ' << packed << ' ' << index << ' ' << model.source_polynomial(ordinary,degree/2)
                  << ' ' << compact(ordinary) << '\n';
    }
    batch_frobenius=nullptr;
}
}

int main(int argc,char** argv) {
    try {
        const bool parents=argc==2 && std::string(argv[1])=="parents";
        require(parents || (argc==2 && std::string(argv[1])=="halve"),"expected parents or halve");
        int count=0;
        long degree;
        ZZ absolute,packed;
        while (std::cin >> degree) {
            require(bool(std::cin>>absolute>>packed),"incomplete parent masks");
            certify_parent(degree,absolute,packed,parents);
            ++count;
        }
        require(std::cin.eof() && (parents ? count==1 : count>0),"incorrect input count");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
