// Original-field tests for the two Seroussi charts and the optional bounded base change.
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace NTL;

namespace {
void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

ZZ integer() {
    ZZ value;
    require(bool(std::cin >> value), "missing integer");
    return value;
}

GF2X polynomial() {
    const auto mask = integer();
    require(mask > 0, "invalid polynomial mask");
    std::vector<unsigned char> bytes(NumBytes(mask));
    BytesFromZZ(bytes.data(), mask, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}

uint64_t tag(const GF2X& a) {
    uint64_t result;
    BytesFromGF2X(reinterpret_cast<unsigned char*>(&result), a, sizeof(result));
    return result;
}

GF2X signed_power(const GF2X& x, const ZZ& exponent, const GF2XModulus& field) {
    if (exponent >= 0) return PowerMod(x, exponent, field);
    return InvMod(PowerMod(x, -exponent, field), field.f);
}

void cross(const GF2XModulus& field) {
    const ZZ group = power2_ZZ(1229)-1;
    const GF2X root = polynomial(), x(1,1);
    std::array<ZZ,4> primes;
    for (auto& p:primes) {
        p=integer();
        require(p>1 && group%p==0, "invalid primary divisor");
    }
    std::vector<ZZ> native(119);
    std::vector<GF2X> height(7);
    for (auto& e:native) e=integer();
    for (auto& d:height) d=polynomial();
    std::set<std::tuple<int,int,int,int>> failures;
    std::vector<uint64_t> residual_tags,multiplier_tags;
    const long size=119L*7*2458;
    residual_tags.reserve(size);
    multiplier_tags.reserve(size);
    for (int index=0; index<4; ++index) {
        const ZZ exponent=group/primes[index];
        const GF2X g=PowerMod(x,exponent,field), r=PowerMod(root,exponent,field), inv_r=InvMod(r,field.f);
        require(!IsOne(r), "sparse root fails a primary test");
        std::vector<GF2X> d, inverse_d;
        for (const auto& v:height) {
            d.push_back(PowerMod(v,exponent,field));
            require(!IsOne(d.back()), "height-two multiplier fails a primary test");
            inverse_d.push_back(InvMod(d.back(),field.f));
        }
        long count=0;
        for (int i=0; i<119; ++i) {
            const GF2X offset=PowerMod(g,native[i]%primes[index],field);
            require(!IsOne(offset), "native multiplier fails a primary test");
            const auto residual=MulMod(r,InvMod(offset,field.f),field);
            for (long sign:{1,-1}) {
                GF2X s=sign==1?offset:InvMod(offset,field.f);
                GF2X p=sign==1?residual:InvMod(residual,field.f);
                for (int h=0; h<1229; ++h) {
                    for (int j=0; j<7; ++j) if (s==d[j]) {
                        failures.emplace(i,j,sign,h);
                        ++count;
                    }
                    if (index==3) {
                        const auto fraction=MulMod(p,inv_r,field);
                        for (int j=0; j<7; ++j) {
                            residual_tags.push_back(tag(MulMod(fraction,d[j],field)));
                            multiplier_tags.push_back(tag(MulMod(s,inverse_d[j],field)));
                        }
                        SqrMod(p,p,field);
                    }
                    SqrMod(s,s,field);
                }
            }
        }
        require(count==std::array<int,4>{68,39,0,0}[index], "incorrect primary exclusions");
    }
    require(failures.size()==107, "incorrect joint exclusions");
    for (const auto& item:failures)
        require(std::get<2>(item)!=1 || std::get<3>(item)!=0, "unshifted quotient fails");
    for (auto* tags:{&residual_tags,&multiplier_tags}) {
        std::sort(tags->begin(),tags->end());
        require(long(tags->size())==size && std::adjacent_find(tags->begin(),tags->end())==tags->end(),
                "non-distinct low-word projections");
    }
    std::cout<<"Verified 107 primary exclusions and distinctness of both collections of 2047514 values.\n";
}

void rational(const GF2XModulus& field) {
    const GF2X anchor=polynomial(), x(1,1);
    const ZZ residue=integer(), modulus=integer(), group=power2_ZZ(1229)-1;
    const long rows=conv<long>(integer());
    require(rows==1 || rows==1229, "incorrect number of bounded searches");
    require(modulus>1 && group%modulus==0 &&
            PowerMod(anchor,group/modulus,field)==PowerMod(x,residue*(group/modulus),field),
            "incorrect change of base in the projected group");
    std::vector<GF2X> conjugates{x};
    for (int j=1; j<1229; ++j) conjugates.push_back(SqrMod(conjugates.back(),field));
    long hits=0, steps=0;
    for (long row=0; row<rows; ++row) {
        const ZZ bound=integer(), a=integer(), b=integer(), c=integer(), d=integer();
        require(abs(a*d-b*c)==modulus && (residue*a-power2_ZZ(row)*b)%modulus==0 &&
                (residue*c-power2_ZZ(row)*d)%modulus==0, "incorrect rational reconstruction lattice");
        require(bound==(rows==1?ZZ(500):power2_ZZ(row==0?72:62)), "unexpected exponent bound");
        const long I=conv<long>(bound*(abs(c)+abs(d))/modulus);
        const long J=conv<long>(bound*(abs(a)+abs(b))/modulus);
        const auto y=conjugates[row];
        const auto p=MulMod(signed_power(anchor,a,field),signed_power(y,-b,field),field);
        const auto q=MulMod(signed_power(anchor,c,field),signed_power(y,-d,field),field);
        std::unordered_multimap<uint64_t,long> table;
        table.reserve(I+1);
        GF2X value(0,1);
        for (long i=0; i<=I; ++i) {
            table.emplace(tag(value),i);
            MulMod(value,value,p,field);
        }
        value=PowerMod(q,J,field);
        const auto inverse=InvMod(q,field.f);
        for (long j=-J; j<=J; ++j) {
            const auto range=table.equal_range(tag(value));
            for (auto it=range.first; it!=range.second; ++it) {
                const auto i=it->second;
                if (i==0 && j==0) continue;
                const ZZ A=i*a+j*c, B=i*b+j*d;
                if (abs(A)>bound || abs(B)>bound || PowerMod(p,i,field)!=value) continue;
                require(signed_power(anchor,A,field)==signed_power(y,B,field), "incorrect candidate equality");
                require(rows==1 && abs(A)==307 && abs(B)==401 && A*401==B*307, "unexpected relation");
                ++hits;
            }
            MulMod(value,value,inverse,field);
        }
        steps+=I+2*J+2;
    }
    require(hits==(rows==1?1:0), "incorrect planted or production count");
    std::cout<<"Verified "<<rows<<" reconstruction lattices, "<<steps<<" progression terms and "<<hits<<" relations.\n";
}
}

int main(int argc,char** argv) {
    try {
        const GF2X f=polynomial();
        require(deg(f)==1229 && IterIrredTest(f), "invalid common field");
        const GF2XModulus field(f);
        if (argc==1) cross(field);
        else if (argc==2 && std::string(argv[1])=="--rational") rational(field);
        else throw std::runtime_error("unexpected arguments");
        std::cin >> std::ws;
        require(std::cin.eof(), "unexpected trailing input");
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
