// Verify 32-trial projectivity certificates for binary degree-64 polynomials.
// Build with c++ -std=c++17 -O3 -march=native -fopenmp check_1229_q256_frontier.cpp -o frontier.
#if defined(__PCLMUL__) && defined(__SSE4_1__)
#include <immintrin.h>
#endif
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using Word = std::uint64_t;
using Wide = unsigned __int128;
using Matrix = std::array<Word,4>;
using Polynomial = std::array<Word,12>;

int degree(Wide x) {
    const Word high = x >> 64;
    if (high) return 127-__builtin_clzll(high);
    return x ? 63-__builtin_clzll(Word(x)) : -1;
}

class Field {
    Word modulus, quotient;
#if defined(__PCLMUL__) && defined(__SSE4_1__)
    static __m128i product(Word a, Word b) {
        return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    }
#else
    static Wide product(Word a, Word b) {
        Wide result=0;
        while (b) {
            result ^= Wide(a)<<__builtin_ctzll(b);
            b &= b-1;
        }
        return result;
    }
#endif
public:
    explicit Field(Word low) : modulus(low), quotient(0) {
        // Low half of floor(T^128/(T^64 + modulus)).
        Wide remainder = Wide(low)<<64, divisor = (Wide(1)<<64)|low;
        for (int i=63; i>=0; --i) if ((remainder>>(64+i))&1) {
            quotient |= Word(1)<<i;
            remainder ^= divisor<<i;
        }
    }
    Word mul(Word a, Word b) const {
        const auto p = product(a,b);
#if defined(__PCLMUL__) && defined(__SSE4_1__)
        const Word high = _mm_extract_epi64(p,1);
        const Word q = high ^ Word(_mm_extract_epi64(product(high,quotient),1));
        return Word(_mm_cvtsi128_si64(p)) ^ Word(_mm_cvtsi128_si64(product(q,modulus)));
#else
        const Word high = p>>64;
        const Word q = high ^ Word(product(high,quotient)>>64);
        return Word(p) ^ Word(product(q,modulus));
#endif
    }
    Word square(Word a) const { return mul(a,a); }
    Word frobenius(Word a, int times) const {
        while (times--) a=square(a);
        return a;
    }
    Word power(Word a, Word n) const {
        Word b=1;
        while (n) {
            if (n&1) b=mul(b,a);
            a=square(a);
            n>>=1;
        }
        return b;
    }
    Word inverse(Word a) const {
        if (!a) throw std::invalid_argument("zero inverse");
        Wide r=a, s=(Wide(1)<<64)|modulus, u=1, v=0;
        while (r!=1) {
            if (degree(r)<degree(s)) { std::swap(r,s); std::swap(u,v); }
            const int shift=degree(r)-degree(s);
            r^=s<<shift;
            u^=v<<shift;
        }
        return Word(u);
    }
    bool irreducible(Word x32) const {
        // The sole prime divisor of 64 is 2.
        if (frobenius(x32,32)!=2) return false;
        Wide a=(Wide(1)<<64)|modulus, b=x32^2;
        while (b) {
            if (degree(a)<degree(b)) std::swap(a,b);
            a ^= b<<(degree(a)-degree(b));
            if (!a) return b==1;
        }
        return false;
    }
};

// Four-bit pieces of the linear map that sends the binary generator to root.
class FrobeniusMap {
    Word table[16][16];
public:
    FrobeniusMap(const Field& field, Word root) {
        Word power=1;
        for (auto& column:table) {
            column[0]=0;
            for (int bit=1;bit<16;bit*=2) {
                for (int i=0;i<bit;++i) column[bit+i]=column[i]^power;
                power=field.mul(power,root);
            }
        }
    }
    Word operator()(Word value) const {
        Word image=0;
        for (const auto& column:table) { image^=column[value&15]; value>>=4; }
        return image;
    }
};

int polynomial_degree(const Polynomial& p) {
    for (int i=int(p.size())-1; i>=0; --i) if (p[i]) return i;
    return -1;
}
Polynomial monic(Polynomial p, const Field& field) {
    const int d=polynomial_degree(p);
    if (d>=0 && p[d]!=1) {
        const Word unit=field.inverse(p[d]);
        for (int i=0; i<=d; ++i) p[i]=field.mul(p[i],unit);
    }
    return p;
}
Polynomial divide(Polynomial& remainder, const Polynomial& divisor, const Field& field) {
    Polynomial quotient{};
    const int d=polynomial_degree(divisor);
    if (d<0 || divisor[d]!=1) throw std::invalid_argument("divisor is not monic");
    for (int i=polynomial_degree(remainder); i>=d; --i) {
        const Word a=remainder[i];
        quotient[i-d]=a;
        remainder[i]=0;
        for (int k=0; k<d; ++k) remainder[i-d+k]^=field.mul(a,divisor[k]);
    }
    return quotient;
}
Polynomial gcd(Polynomial a, Polynomial b, const Field& field) {
    while (polynomial_degree(b)>=0) {
        b=monic(b,field);
        divide(a,b,field);
        std::swap(a,b);
    }
    return monic(a,field);
}
// T^(2^n)+T modulo a monic polynomial of degree at most five.
Polynomial fixed_points(const Polynomial& p, int n, const Field& field) {
    Polynomial v{};
    v[1]=1;
    const int d=polynomial_degree(p);
    // The reductions of T^(2j) are fixed throughout this calculation.
    std::array<Polynomial,5> even{};
    for (int j=(d+1)/2;j<d;++j) {
        even[j][2*j]=1;
        divide(even[j],p,field);
    }
    for (int i=0; i<n; ++i) {
        Polynomial next{};
        for (int j=0; 2*j<d; ++j) next[2*j]=field.square(v[j]);
        for (int j=(d+1)/2; j<d; ++j) {
            const Word a=field.square(v[j]);
            for (int k=0;k<d;++k) next[k]^=field.mul(a,even[j][k]);
        }
        v=next;
    }
    v[1]^=1;
    return v;
}
Matrix triple(Word u, Word v, Word w, const Field& field) {
    return {w^v,field.mul(u,w^v),w^u,field.mul(v,w^u)};
}

// Binary linear images, with lifts carried along by the same row operations.
class BinaryImage {
    std::array<Word,64> pivot{}, lift{};
public:
    bool reduce(Word& value, Word& preimage, bool insert) {
        while (value) {
            const int j=63-__builtin_clzll(value);
            if (!pivot[j]) {
                if (insert) { pivot[j]=value; lift[j]=preimage; }
                return false;
            }
            value^=pivot[j];
            preimage^=lift[j];
        }
        return true;
    }
};

class Target {
    Field field;
    FrobeniusMap q_power, bar;
    Word conjugate, generator, generator_q, invariant, theta, theta_q;
    Matrix input;
    std::array<Word,32> direction{}, constant{}, coefficient{};

    Polynomial fixed32(const Polynomial& p) const {
        // For Y = T^q mod p, Frobenius sends sum c_j T^j to sum c_j^q Y^j.
        const int d=polynomial_degree(p);
        Polynomial value=fixed_points(p,8,field);
        value[1]^=1;
        std::array<Polynomial,5> powers{};
        powers[0][0]=1;
        powers[1]=value;
        for (int j=2;j<d;++j) {
            auto& power=powers[j];
            if (j%2==0) {
                for (int k=0;k<d;++k) power[2*k]=field.square(powers[j/2][k]);
            } else {
                for (int k=0;k<d;++k)
                    for (int l=0;l<d;++l) power[k+l]^=field.mul(powers[j-1][k],value[l]);
            }
            divide(power,p,field);
        }
        for (int step=1;step<4;++step) {
            Polynomial next{};
            next[0]=q_power(value[0]);
            for (int j=1;j<d;++j) {
                const Word coefficient=q_power(value[j]);
                for (int k=0;k<d;++k) next[k]^=field.mul(coefficient,powers[j][k]);
            }
            value=next;
        }
        value[1]^=1;
        return value;
    }

    Word quadratic_norm(const Polynomial& quadratic) const {
        std::array<Word,65> p{};
        p[0]=1;
        Word a=quadratic[1], b=quadratic[0];
        for (int i=0; i<32; ++i) {
            for (int j=2*i+2; j>=0; --j) {
                Word term=j>=2?p[j-2]:0;
                if (j>=1 && j-1<=2*i) term^=field.mul(a,p[j-1]);
                if (j<=2*i) term^=field.mul(b,p[j]);
                p[j]=term;
            }
            a=field.square(a);
            b=field.square(b);
        }
        Word low=0;
        if (p[64]!=1) throw std::logic_error("wrong coefficient norm degree");
        for (int j=0; j<64; ++j) {
            if (p[j]>1) throw std::logic_error("nonbinary norm coefficient");
            low|=p[j]<<j;
        }
        return low;
    }
public:
    explicit Target(Word modulus) : field(modulus), q_power(field,field.frobenius(2,8)),
                                    bar(field,field.frobenius(2,32)) {
        const Word z=2;
        conjugate=bar(z);
        if (!field.irreducible(conjugate)) throw std::invalid_argument("reducible binary label");
        const Word gamma=field.frobenius(conjugate,24), gamma_bar=field.frobenius(z,24);
        const Word reciprocal=field.inverse(z);
        const Word beta=field.frobenius(z,2)^field.mul(field.square(z),z)^1^reciprocal^field.square(reciprocal);
        const Word beta_bar=bar(beta);
        const Word step=gamma^gamma_bar;
        if (!step || beta==beta_bar || gamma==beta || gamma_bar==beta)
            throw std::invalid_argument("degenerate cross-ratio");
        input=triple(gamma,gamma_bar,beta,field);
        invariant=field.mul(field.mul(gamma^beta,gamma_bar^beta_bar),field.inverse(field.mul(step,beta^beta_bar)));
        theta=field.mul(gamma,field.inverse(step));
        theta_q=q_power(theta);

        Word g=z, gb=conjugate;
        generator=g^gb;
        while (q_power(q_power(generator))==generator) {
            g=field.mul(g,z); gb=field.mul(gb,conjugate); generator=g^gb;
        }
        generator_q=q_power(generator);
        BinaryImage differences, constants;
        int fixed_count=0, scalar_count=24;
        Word v=1, vq=1;
        for (int i=0; i<32; ++i) {
            // The first 24 directions span the half field modulo F_256.
            const Word delta=v^vq;
            Word image=delta, unused=0;
            if (!differences.reduce(image,unused,true)) {
                if (fixed_count>=24) throw std::logic_error("incorrect difference rank");
                direction[fixed_count]=v;
                constant[fixed_count]=field.square(delta);
                coefficient[fixed_count++]=delta;
            }
            // The trace to F_256 supplies eight independent c*theta directions.
            const Word c=delta^q_power(q_power(delta));
            image=c; unused=0;
            if (!constants.reduce(image,unused,true)) {
                if (scalar_count>=32) throw std::logic_error("incorrect trace rank");
                const Word d=field.mul(c,theta^theta_q);
                direction[scalar_count]=field.mul(c,theta);
                constant[scalar_count]=field.square(d)^field.mul(invariant,field.square(c));
                coefficient[scalar_count++]=d^field.mul(invariant,c);
            }
            v=field.mul(v,generator); vq=field.mul(vq,generator_q);
        }
        if (fixed_count!=24 || scalar_count!=32) throw std::logic_error("incomplete parameter basis");
    }

    // Test the determinant and the residual in the original degree-64 field.
    // Return 1 for a split residual and 2 for precisely one irreducible quadratic.
    int classify(Word image, bool permit_quadratic, Word& child) const {
        const Word image_bar=bar(image), image_q=q_power(image);
        if (image==image_bar || image==image_q || image_bar==image_q) return false;
        const auto [a,b,c,d]=input;
        const auto [e,f,g,h]=triple(image,image_bar,image_q,field);
        Matrix m{field.mul(h,a)^field.mul(f,c),field.mul(h,b)^field.mul(f,d),
                 field.mul(g,a)^field.mul(e,c),field.mul(g,b)^field.mul(e,d)};
        if (field.mul(m[0],m[3])==field.mul(m[1],m[2])) return false;
        for (Word entry:m) if (entry) {
            const Word scale=field.inverse(entry);
            for (Word& v:m) {
                v=field.mul(v,scale);
                if (bar(v)!=v) return false;
            }
            break;
        }
        const auto [A,B,C,D]=m;
        const Word aq=q_power(A), bq=q_power(B);
        const Word cq=q_power(C), dq=q_power(D);
        const Word i0=field.mul(A,dq)^field.mul(C,bq), i1=field.mul(A,cq)^field.mul(C,aq);
        const Word j0=field.mul(B,dq)^field.mul(D,bq), j1=field.mul(B,cq)^field.mul(D,aq);
        Polynomial compact{i0,i0^i1,i0^i1^j0,i1^j1,0,i0,i0^i1,i1};
        Polynomial target{field.mul(2,conjugate),2^conjugate,1};
        Polynomial residual=monic(divide(compact,target,field),field);
        if (polynomial_degree(compact)>=0 || polynomial_degree(residual)<0) return false;
        if (polynomial_degree(residual)<2) return 1;
        const Polynomial roots=fixed32(residual);
        if (polynomial_degree(roots)<0) return 1;
        if (!permit_quadratic) return 0;
        const Polynomial linear=gcd(residual,roots,field);
        const Polynomial quadratic=divide(residual,linear,field);
        if (polynomial_degree(residual)>=0 || polynomial_degree(quadratic)!=2 ||
            polynomial_degree(gcd(quadratic,linear,field))!=0 ||
            polynomial_degree(fixed_points(quadratic,64,field))>=0) return false;
        child=quadratic_norm(quadratic);
        return 2;
    }

    template<class Visitor>
    bool interval(std::uint32_t interval, Visitor visit) const {
        Word v=field.power(generator,Word(interval)*32), vq=q_power(v);
        for (int i=0; i<32; ++i) {
            v=field.mul(v,generator); vq=field.mul(vq,generator_q);
            const Word delta=v^vq;
            if (!delta) continue;
            BinaryImage system;
            std::array<Word,32> kernel{};
            unsigned dimension=0;
            for (int j=0; j<32; ++j) {
                Word y=constant[j]^field.mul(delta,coefficient[j]), lift=direction[j];
                if (system.reduce(y,lift,true)) kernel[dimension++]=lift;
            }
            Word t=field.mul(v,theta);
            const Word d=t^field.mul(vq,theta_q);
            Word rhs=field.square(d)^field.mul(delta,d)^field.mul(invariant,field.mul(v,vq)), lift=0;
            if (!system.reduce(rhs,lift,false)) continue;
            t^=lift;
            for (Word j=0; j<(Word(1)<<dimension); ++j) {
                if (j) t^=kernel[__builtin_ctzll(j)];
                if (visit(t)) return true;
            }
        }
        return false;
    }
};

struct Witness {
    Word mask;
    std::uint32_t primary, auxiliary;
    bool repair;
};
bool verify(const Witness& w) {
    Target target(w.mask);
    return target.interval(w.primary,[&](Word t) {
        Word child=0;
        if (target.classify(t,w.repair,child)!=(w.repair?2:1)) return false;
        if (!w.repair) return true;
        try {
            Target next(child);
            return next.interval(w.auxiliary,[&](Word s) {
                Word unused=0;
                return next.classify(s,false,unused)==1;
            });
        } catch (const std::invalid_argument&) {
            // Another image in this interval may give a different auxiliary.
            return false;
        }
    });
}

// Search both bands without an index. Previously tried child bands are
// remembered when the search rectangle grows. Every valid pair of intervals
// within the final bounds is covered unless a witness has already been found.
int recover(Word mask, unsigned max_primary, unsigned max_auxiliary) {
    Target input(mask);
    std::vector<Word> children;
    std::unordered_set<Word> seen;
    unsigned primary=0, auxiliary=0;
    for (std::uint64_t step=1;;step*=4) {
        const unsigned p_end=std::min<std::uint64_t>(max_primary,step);
        const unsigned a_end=std::min<std::uint64_t>(max_auxiliary,2*step);
        const auto earlier=children.size();
        for (;primary<p_end;++primary) {
            if (input.interval(primary,[&](Word t) {
                Word child=0;
                const int kind=input.classify(t,true,child);
                if (kind==2 && seen.insert(child).second) children.push_back(child);
                return kind==1;
            })) return 1;
        }
        for (std::size_t j=0;j<children.size();++j) {
            unsigned a=j<earlier?auxiliary:0;
            if (a==a_end) continue;
            try {
                Target next(children[j]);
                for (;a<a_end;++a) {
                    if (next.interval(a,[&](Word t) {
                        Word unused=0;
                        return next.classify(t,false,unused)==1;
                    })) return 2;
                }
            } catch (const std::invalid_argument&) {
                // A degenerate child may have no ordinary pencil.
            }
        }
        auxiliary=a_end;
        if (primary==max_primary && auxiliary==max_auxiliary) return 0;
    }
}
std::uint32_t extra(std::istream& in) {
    std::uint32_t result=0;
    for (int shift=0; shift<=21; shift+=7) {
        const int c=in.get();
        if (c<0) throw std::invalid_argument("truncated interval");
        result|=std::uint32_t(c&127)<<shift;
        if (!(c&128)) return result;
    }
    throw std::invalid_argument("oversized interval");
}
} // namespace

int main(int argc, char** argv) {
    const bool exhaustive=argc==5 && std::string(argv[2])=="--search";
    if (argc!=3 && !exhaustive) return 2;
    std::ifstream masks(argv[1],std::ios::binary), certificate;
    unsigned max_primary=0, max_auxiliary=0;
    if (exhaustive) {
        max_primary=std::stoul(argv[3]);
        max_auxiliary=std::stoul(argv[4]);
        if (!max_primary || !max_auxiliary) throw std::invalid_argument("empty interval search");
    } else {
        certificate.open(argv[2],std::ios::binary);
        if (!certificate) throw std::runtime_error("cannot open certificate file");
    }
    if (!masks) throw std::runtime_error("cannot open mask file");
    std::uint64_t direct=0, repairs=0;
    Word previous=0;
    while (masks.peek()!=EOF) {
        std::vector<Witness> batch;
        batch.reserve(4096);
        while (batch.size()<4096 && masks.peek()!=EOF) {
            Word h=0;
            for (int j=0;j<8;++j) {
                const int b=masks.get();
                if (b<0) throw std::invalid_argument("truncated binary mask");
                h=(h<<8)|unsigned(b);
            }
            if (!(h&1) || h<=previous) throw std::invalid_argument("masks are not strictly increasing");
            previous=h;
            const int c=exhaustive?0:certificate.get();
            if (c<0 || (!(c&4) && (c&0xb8))) throw std::invalid_argument("invalid interval code");
            Witness w{h,unsigned(c&3),unsigned((c>>3)&7),bool(c&4)};
            if (c&64) w.primary|=extra(certificate)<<2;
            if (c&128) w.auxiliary|=extra(certificate)<<3;
            batch.push_back(w);
        }
        long failures=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(+:failures,direct,repairs)
        for (long i=0;i<long(batch.size());++i) {
            try {
                const Witness& w=batch[i];
                const int kind=exhaustive?recover(w.mask,max_primary,max_auxiliary):
                                          (verify(w)?1+int(w.repair):0);
                if (kind==1) ++direct;
                else if (kind==2) ++repairs;
                else ++failures;
            }
            catch (const std::exception&) { ++failures; }
        }
        if (failures) throw std::runtime_error("unverified degree-64 witness in batch ending at "+std::to_string(previous));
    }
    if (!exhaustive && certificate.peek()!=EOF) throw std::invalid_argument("trailing certificate bytes");
    std::cout<<direct<<" "<<repairs<<"\n";
}
