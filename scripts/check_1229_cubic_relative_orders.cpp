// Relative order tests for the 1,955 untranslated irreducible cubic fibres.
// Compile with C++17, NTL, GMP and OpenMP. The Python driver supplies the data.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using namespace NTL;
constexpr int n = 1229;
using Taps = std::array<int,3>;
using Factors = std::array<ZZ,7>;

GF2X sparse(const Taps& taps) {
    GF2X f;
    for (int e : {0,taps[0],taps[1],taps[2],n}) SetCoeff(f,e);
    return f;
}

GF2X u_polynomial(const Taps& taps) {
    GF2X numerator;
    SetCoeff(numerator,3); SetCoeff(numerator,0);
    GF2X f;
    for (int e : {0,taps[0],taps[1],taps[2],n}) f += power(numerator,e) << (n-e);
    return f;
}

// Split f_beta(X) according to the exponent modulo 3, take the cubic norm,
// then substitute V=Z^3+Z. The supplied taps define r=1/beta.
GF2X z_polynomial(const Taps& taps) {
    std::array<GF2X,3> parts;
    for (int e : {0,n-taps[2],n-taps[1],n-taps[0],n}) SetCoeff(parts[e%3],e/3);
    const auto& [a,b,c] = parts;
    GF2X cubic=power(a,3)+(power(b,3)<<1)+(power(c,3)<<2)+((a*b*c)<<1);
    GF2X result;
    for (int i=deg(cubic);i>=0;--i) {
        result = (result<<3)+(result<<1);
        if (IsOne(coeff(cubic,i))) result+=1;
    }
    return result;
}

int seven_class(const GF2X& s, const GF2XModulus& field) {
    if (IsOne(s)) return 0;
    GF2X s2=SqrMod(s,field), s3=MulMod(s,s2,field);
    if (IsOne(s3+s)) return 1;
    if (IsOne(s3+s2)) return 2;
    throw std::runtime_error("unexpected seventh root of unity");
}

struct Result { int missing, residual, base_residual, seven; };

Result test(const Taps& taps, bool in_z, const ZZ& q, const ZZ& relative,
            const ZZ& L, const ZZ& K, const Factors& primes) {
    GF2X f=in_z ? z_polynomial(taps) : u_polynomial(taps);
    if (deg(f)!=3*n || IsZero(ConstTerm(f))) throw std::runtime_error("bad cubic modulus");
    GF2XModulus field(f);
    // U and Z^(q-1)=U^(2(q-1)) have the same order. Their seventh-root
    // projections are mutual inverses since 2(q-1) is -1 modulo seven.
    ZZ power_multiplier=in_z ? q-1 : ZZ(1);
    GF2X s=PowerXMod(power_multiplier*(relative/L),field);
    if (!IsOne(PowerMod(s,L,field))) throw std::runtime_error("relative norm differs from one");
    int missing=0, seven=0;
    for (size_t j=0;j<primes.size();++j) {
        GF2X t=PowerMod(s,L/primes[j],field);
        if (IsOne(t)) missing |= 1<<j;
        if (j==0) {
            if (in_z) t=InvMod(t,f);
            seven=seven_class(t,field);
        }
    }
    bool residual=!IsOne(PowerXMod(power_multiplier*L,field));
    bool base_residual=!IsOne(PowerXMod(K,GF2XModulus(sparse(taps))));
    return {missing,residual,base_residual,seven};
}

// Multiplication by an element of the base field does not affect these
// projections. Include the exponent q-1 to remove the base component.
struct Parts {
    std::array<GF2X,8> v;
    int missing() const {
        int result=0;
        for (int i=0;i<8;++i) if (IsOne(v[i])) result|=1<<i;
        return result;
    }
};
Parts parts(const GF2X& w,const GF2XModulus& f,const ZZ& q,const ZZ& relative,
            const ZZ& L,const Factors& primes) {
    GF2X s=PowerMod(w,(q-1)*(relative/L),f); Parts result;
    for (int i=0;i<7;++i) result.v[i]=PowerMod(s,L/primes[i],f);
    result.v[7]=PowerMod(w,(q-1)*L,f);
    return result;
}

struct Lift { int original, j, k; };
Lift lift(const Taps& taps,const ZZ& q,const ZZ& relative,const ZZ& L,const Factors& primes) {
    GF2X f=u_polynomial(taps); GF2XModulus field(f); GF2X u;SetX(u);
    GF2X r=SqrMod(u,field)+InvMod(u,f), a(1);
    Parts base=parts(u,field,q,relative,L,primes), cur=parts(u+1,field,q,relative,L,primes);
    int original=cur.missing(), j=0;
    if ((base.missing() & ~1)!=0) throw std::runtime_error("unexpected U order class");
    if (original&base.missing()&1) {
        do {
            ++j; a=MulMod(a,r,field);
            if (j>32) throw std::runtime_error("missing seventh-root direction");
        } while (IsOne(PowerMod(u+a,(q-1)*(relative/7),field)));
        cur=parts(u+a,field,q,relative,L,primes);
    }
    int k=0;
    while (cur.missing()) {
        if (++k>9) throw std::runtime_error("no admissible small exponent");
        for (int i=0;i<8;++i) cur.v[i]=MulMod(cur.v[i],base.v[i],field);
    }
    return {original,j,k};
}

struct Choice { Taps taps; int j, k; };

// Recover r and U from the independent Z generator and exponentiate the
// normalized element itself, including the norm equality in the original field.
void verify_normalized(const Choice& choice, const ZZ& q, const ZZ& relative,
                       const ZZ& L, const Factors& primes) {
    GF2X f=z_polynomial(choice.taps); GF2XModulus field(f); GF2X z; SetX(z);
    ZZ cube_root=(2*q-1)/3;
    GF2X beta=PowerMod(PowerMod(z,3,field)+z,cube_root,field), r=InvMod(beta,f);
    GF2X u=MulMod(beta,InvMod(z+1,f),field);
    if (PowerMod(u,3,field)+MulMod(r,u,field)!=1 || SqrMod(u,field)!=MulMod(z,r,field))
        throw std::runtime_error("Z to U transport failed");
    GF2X a=PowerMod(r,choice.j,field);
    GF2X norm=PowerMod(a,3,field)+MulMod(r,a,field)+1;
    GF2X scalar=PowerMod(MulMod(r,InvMod(norm,f),field),cube_root,field);
    GF2X value=MulMod(MulMod(scalar,PowerMod(u,choice.k,field),field),u+a,field);
    if (PowerMod(value,relative,field)!=r || parts(value,field,q,relative,L,primes).missing()!=0)
        throw std::runtime_error("normalized lift norm or order failed");
}

std::string key(const GF2X& x) {
    std::string bytes(NumBytes(x),'\0');
    if (!bytes.empty()) BytesFromGF2X(reinterpret_cast<unsigned char*>(&bytes[0]),x,bytes.size());
    return bytes;
}

// Log of the U projection relative to the independently chosen projection of U+1.
// Negative values distinguish a trivial base with nontrivial (-1) or trivial (-2) target.
long small_log(const Taps& taps, long p, const ZZ& q, const ZZ& relative) {
    auto f=u_polynomial(taps); GF2XModulus field(f); GF2X u; SetX(u);
    GF2X g=PowerMod(u+1,(q-1)*(relative/p),field), t=PowerXMod(relative/p,field);
    if (!IsOne(PowerMod(g,p,field)) || !IsOne(PowerMod(t,p,field))) throw std::runtime_error("bad projections");
    if (IsOne(g)) return IsOne(t) ? -2 : -1;
    if (IsOne(t)) return 0;
    long step=1; while (step*step<p) ++step;
    std::unordered_map<std::string,long> babies; GF2X v(1);
    for (long i=0;i<step;++i) { babies.emplace(key(v),i); v=MulMod(v,g,field); }
    GF2X delta=InvMod(v,f); v=t;
    for (long j=0;j<step;++j) {
        auto found=babies.find(key(v));
        if (found!=babies.end()) {
            long log=(j*step+found->second)%p;
            if (PowerMod(g,log,field)!=t) throw std::runtime_error("log fails exponentiation");
            return log;
        }
        v=MulMod(v,delta,field);
    }
    throw std::runtime_error("missing logarithm");
}
}

int main(int argc,char** argv) {
    using namespace NTL;
    if (argc!=2) return 1;
    std::string mode=argv[1];
    if (mode!="u" && mode!="z" && mode!="logs" && mode!="lifts" && mode!="normalized") return 1;
    Factors primes; ZZ L(1),K;
    if (!(std::cin>>K) || K<=1) return 1;
    for (auto& p:primes) { if (!(std::cin>>p) || p<=1) return 1; L*=p; }
    ZZ q=power2_ZZ(n), relative=q*q+q+1;
    if (primes[0]!=7 || relative%L!=0 || GCD(L,relative/L)!=1 || (q-1)%K!=0) return 1;
    std::vector<Taps> rows; std::vector<Choice> choices; Taps t;
    while (std::cin>>t[0]>>t[1]>>t[2]) {
        if (!(0<t[0] && t[0]<t[1] && t[1]<t[2] && t[2]<n)) return 1;
        rows.push_back(t);
        if (mode=="normalized") {
            int j,k;
            if (!(std::cin>>j>>k) || j<0 || j>32 || k<0 || k>9) return 1;
            choices.push_back({t,j,k});
        }
    }
    if (!std::cin.eof() || rows.empty()) return 1;
    if (mode=="normalized") {
        #pragma omp parallel for schedule(dynamic)
        for (size_t i=0;i<choices.size();++i) verify_normalized(choices[i],q,relative,L,primes);
        std::cout<<choices.size()<<'\n';
        std::cout<<choices.size()<<'\n';
    } else if (mode=="lifts") {
        std::vector<Lift> result(rows.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i=0;i<rows.size();++i) result[i]=lift(rows[i],q,relative,L,primes);
        for (auto [original,j,k]:result) std::cout<<original<<' '<<j<<' '<<k<<'\n';
    } else if (mode=="logs") {
        for (const auto& taps:rows) {
            for (int j=0;j<3;++j) std::cout<<small_log(taps,conv<long>(primes[j]),q,relative)<<' ';
            std::cout<<'\n';
        }
    } else {
        std::vector<Result> results(rows.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i=0;i<rows.size();++i) results[i]=test(rows[i],mode=="z",q,relative,L,K,primes);
        for (auto [missing,residual,base_residual,seven]:results)
            std::cout<<missing<<' '<<residual<<' '<<base_residual<<' '<<seven<<'\n';
    }
}
