// Build the real cubic pencil's scalar-fibre system. Compile with C++17, OpenMP and NTL (-lntl).
// Builder arguments: selected-circle uint32 file, 36871 scalar uint16 file, output directory, optional wide scalar file.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <NTL/ZZ.h>

using Word = uint32_t;
using Scalar = uint16_t;
using namespace std;
namespace fs = std::filesystem;
constexpr int q=1024, field_size=q*q, delta=246, p=36871;
using Quadratic=array<Word,3>;
constexpr Quadratic numerator{932,1,689}, denominator{1,609,205};
Scalar mult[q][q],squares[q],inverse_real[q];

void require(bool value,const char* message) {
    if(!value) throw runtime_error(message);
}

template<class T> vector<T> read(const fs::path& path) {
    ifstream input(path,ios::binary|ios::ate);
    require(bool(input),"cannot open data file");
    auto n=input.tellg();
    require(n>=0 && n%sizeof(T)==0,"invalid binary length");
    vector<T> result(n/sizeof(T));
    input.seekg(0);
    input.read(reinterpret_cast<char*>(result.data()),n);
    require(bool(input),"truncated binary data");
    return result;
}
template<class T> void write(const fs::path& path,const vector<T>& values) {
    ofstream output(path,ios::binary);
    output.write(reinterpret_cast<const char*>(values.data()),values.size()*sizeof(T));
    require(bool(output),"cannot write binary data");
}

void field_tables() {
    for(int i=0;i<q;i++) for(int j=0;j<q;j++) {
        int v=0,y=i;
        for(int k=j;k;k>>=1) {
            if(k&1) v^=y;
            y<<=1;
            if(y&q) y^=0x409;
        }
        mult[i][j]=v;
        if(v==1) inverse_real[i]=j;
        if(i==j) squares[i]=v;
    }
}
// k=B[omega], omega^2+omega=[246]. low() is the constant term.
int low(Word a){return a&(q-1);}
int high(Word a){return a>>10;}
Word pair_of(Scalar a,Scalar b){return a+(Word(b)<<10);}
Word product(Word x,Word y) {
    int a=low(x),b=high(x),c=low(y),d=high(y);
    return pair_of(mult[a][c]^mult[delta][mult[b][d]],mult[a^b][c^d]^mult[a][c]);
}
Word square(Word a){return pair_of(squares[low(a)]^mult[delta][squares[high(a)]],squares[high(a)]);}
Word conjugate(Word a){return a^high(a);}
Word norm(Word a){return product(a,conjugate(a));}
Word inverse(Word a){
    Word n=norm(a);
    require(n>0&&n<q,"noninvertible constant");
    return product(inverse_real[n],conjugate(a));
}
Word evaluate(const Quadratic& f,Word z){return product(product(f[2],z)^f[1],z)^f[0];}
uint64_t quartic(Word s,Word n) {
    return (1ULL<<40)|(uint64_t(high(s))<<30)|(uint64_t(norm(s)^high(n))<<20)|
           (uint64_t(high(product(s,conjugate(n))))<<10)|norm(n);
}

struct Line {Scalar a0,a1,c0,c1; Word point;};
struct Exceptional {Scalar band,c0,slope,r_slope; Word point;};

// For b=a+r*omega the condition U*V+b*U+bar(b)*V=c in B gives a single
// affine line in (r,a,c), with the following separately counted exceptions.
vector<array<Word,6>> compact_roots(const vector<Word>& tags,const Quadratic& f,const Quadratic& g,
                                    bool pair_conjugates, vector<Word>* all_tags=nullptr) {
    Quadratic fbar,gbar;
    for(int i=0;i<3;i++){fbar[i]=conjugate(f[i]);gbar[i]=conjugate(g[i]);}
    vector<vector<Word>> tags_by_band(all_tags?q:0);
    vector<Line> lines;
    vector<Exceptional> exceptions;
    for(Word t=0;t<field_size;t++) {
        Word h=square(t)^t^delta;
        if(h==0)continue;
        Word image=product(6,inverse(h)),gt=evaluate(gbar,t),gr=evaluate(g,image);
        if(!gt||!gr)continue;
        Word U=product(evaluate(f,image),inverse(gr)),V=product(evaluate(fbar,t),inverse(gt));
        Word uv=product(U,V),w=U^conjugate(V);
        Scalar s=high(uv),c0=low(uv),d=low(U)^low(V),e=low(V)^mult[delta][high(w)];
        if(high(w)) {
            Scalar a=mult[s][inverse_real[high(w)]],b=mult[low(w)^high(w)][inverse_real[high(w)]];
            lines.push_back({a,b,Scalar(c0^mult[a][d]),Scalar(e^mult[b][d]),t});
        } else if(low(w)||!s) {
            exceptions.push_back({Scalar(low(w)?mult[s][inverse_real[low(w)]]:q),c0,d,e,t});
        }
    }
    vector<array<Word,6>> roots(tags.size());
    vector<unsigned> hits(tags.size());
    long long real_count=0,nonreal_count=0;
#pragma omp parallel for reduction(+:real_count,nonreal_count) schedule(dynamic,1)
    for(int r=0;r<q;r++) {
        vector<uint8_t> count(field_size);
        vector<int> selected(field_size,-1);
        auto it=lower_bound(tags.begin(),tags.end(),Word(r)<<20);
        for(;it!=tags.end()&&((*it)>>20)==Word(r);++it)selected[*it&(field_size-1)]=it-tags.begin();
        auto add=[&](int a,int c,Word point){
            int key=(a<<10)+c,j=selected[key];
            if(count[key]<7)++count[key];
            if(j>=0){
                unsigned h=hits[j]++;
                if(h<6)roots[j][h]=point;
            }
        };
        auto row=mult[r];
        for(const auto& t:lines)add(t.a0^row[t.a1],t.c0^row[t.c1],t.point);
        for(const auto& t:exceptions)if(t.band==r||t.band==q)
            for(int a=0;a<q;a++)add(a,t.c0^mult[a][t.slope]^row[t.r_slope],t.point);
        for(int a=0;a<q;a++) {
            if(pair_conjugates&&r&&a>(a^r))continue;
            auto singular=norm(pair_of(a,r));
            for(int c=0;c<q;c++)if(Word(c)!=singular) {
                auto k=a*q+c;
                if(count[k]>6)abort();
                if(count[k]==6) {
                    if(r)++nonreal_count;else ++real_count;
                    if(all_tags)tags_by_band[r].push_back((Word(r)<<20)+k);
                }
            }
        }
    }
    if(all_tags)for(auto& band:tags_by_band)all_tags->insert(all_tags->end(),band.begin(),band.end());
    if(pair_conjugates)require(real_count==110312&&nonreal_count==743329,"incorrect cubic census");
    else require(real_count==1427&&nonreal_count==1508938,"incorrect sextic census");
    require(count(hits.begin(),hits.end(),6u)==(long)tags.size(),"a selected compact has fewer than six roots");
    cout<<real_count<<" real and "<<nonreal_count<<" nonreal circles with six distinct finite roots.\n";
    return roots;
}

using Big = NTL::ZZ;
using Digits = array<uint32_t,30>;
Big unpack(const Digits& in){
    Big v(0);
    for(int j=29;j>=0;j--){v<<=32;v+=in[j];}
    return v;
}
void build(const vector<Word>& tags,const vector<Scalar>& logs,const fs::path& work,
           const vector<Digits>& full) {
    field_tables();
    require(tags.size()==262144 && is_sorted(tags.begin(),tags.end()) &&
            adjacent_find(tags.begin(),tags.end())==tags.end() && tags.back()<(1u<<30),
            "invalid selected rows");
    auto roots=compact_roots(tags,numerator,denominator,true);
    vector<int> asroot(field_size,-1),col(field_size,-1),index(field_size,-1),small(field_size),log_value(field_size);
    Big modulus(0);
    vector<Digits> known_big,full_rhs;
    if(!full.empty()){
        require(full.size()==524801,"incorrect cofactor scalar count");
        modulus=unpack(full[0]);
        require(modulus>1 && NTL::IsOdd(modulus) && unpack(full[1])==1,"incorrect cofactor header or anchor");
        known_big.resize(field_size);
        full_rhs.resize(tags.size());
    }
    vector<int> base_index(field_size);
    vector<uint64_t> masks;
    vector<Word> torus;
    for(Word t=0;t<field_size;t++)asroot[square(t)^t]=t;
    int n=0;
    for(int s=0;s<q;s++)for(int m=0;m<q;m++)
        if(!s||high(asroot[mult[m][inverse_real[squares[s]]]])!=0)index[s*q+m]=n++;
    require(n==524800&&logs.size()==524800,"invalid scalar base");
    for(Word t=0;t<field_size;t++) {
        int m=norm(t),i=index[q*high(t)+m];
        require(i>=0,"unknown scalar label");
        log_value[t]=logs[i];base_index[t]=i;
        if(m==1)torus.push_back(t);
    }
    require(torus.size()==1025,"incorrect norm-one subgroup");
    for(Word t=0;t<field_size;t++) {
        if(col[t]>=0)continue;
        Word c=product(t,denominator[0])^numerator[0], b=product(t,denominator[1])^numerator[1],
             a=product(t,denominator[2])^numerator[2];
        auto known=[&](Word z){
            small[t]+=log_value[z];
            if(!full.empty()){
                const auto& digits=full[1+base_index[z]];
                uint64_t carry=0;
                for(int j=0;j<30;j++){carry+=uint64_t(known_big[t][j])+digits[j];known_big[t][j]=carry;carry>>=32;}
                require(!carry,"noncanonical scalar exponent");
            }
        };
        if(!a){if(b)known(product(c,inverse(b)));continue;}
        if(!b){Word z=product(c,inverse(a));for(int j=0;j<19;j++)z=square(z);known(z);known(z);continue;}
        Word s=product(b,inverse(a)),m=product(c,inverse(a));
        int y=asroot[product(m,inverse(square(s)))];
        if(y>=0){Word z=product(s,y);known(z);known(z^s);continue;}
        require(t!=conjugate(t)&&col[conjugate(t)]<0,"incorrect quartic conjugacy");
        col[t]=col[conjugate(t)]=masks.size();
        masks.push_back(quartic(s,m));
    }
    require(masks.size()==262144,"incorrect number of missing quartics");
    vector<Word> ptr(tags.size()+1),entries,rhs(tags.size());entries.reserve(107000000);
    for(size_t i=0;i<tags.size();i++) {
        Word b=tags[i]>>10,c=low(tags[i]),r=high(b),n=norm(b)^c;
        require(n>0&&(!r||low(b)<low(conjugate(b))),"singular or duplicate circle orientation");
        Word radius=n;for(int j=0;j<9;j++)radius=squares[radius];
        int64_t total=2;
        array<int64_t,30> acc{};
        for(auto z:roots[i]){
            total+=q*log_value[z];
            if(!full.empty())for(int j=0;j<30;j++)acc[j]+=int64_t(q)*full[1+base_index[z]][j];
        }
        auto m=mult[radius];
        for(Word s:torus) {
            Word t=conjugate(b)^pair_of(m[low(s)],m[high(s)]);
            if(col[t]<0){
                total-=small[t];
                if(!full.empty())for(int j=0;j<30;j++)acc[j]-=known_big[t][j];
                continue;
            }
            if(r||t<conjugate(t))entries.push_back(col[t]);
        }
        ptr[i+1]=entries.size();
        auto value=(total%p+p)%p;
        rhs[i]=(r?value:value*((p+1)/2))%p;
        if(!full.empty()){
            Big z(0);
            for(int j=29;j>=0;j--){z*=Big(1)<<32;z+=acc[j];}
            z=(z+2)%modulus;
            if(z<0)z+=modulus;
            if(!r){if(NTL::IsOdd(z))z+=modulus;z>>=1;}
            for(auto& digit:full_rhs[i]){digit=static_cast<uint32_t>(NTL::trunc_long(z,32));z>>=32;}
            require(NTL::IsZero(z),"oversized cofactor residue");
        }
    }
    require(entries.size()==106067745,"incorrect number of unit entries");
    write(work/"sq.masks",masks);write(work/"sq.ptr",ptr);write(work/"sq.col",entries);
    write(work/"sq.roots",roots);write(work/"sq.rhs",rhs);
    if(!full.empty())write(work/"sq.rhs-C",full_rhs);
    cout<<tags.size()<<" rows, "<<masks.size()<<" columns, "<<entries.size()<<" unit entries.\n";
}
// Enumerate the nonsplit fibres and six-regular-root circles for the nonreal
// primary matrix whose compact residual has three linear factors.
void sextic_census(const fs::path& work){
    constexpr Quadratic f{804,121888,56049},g{121943,610,487862};
    field_tables();
    vector<Word> tags;
    compact_roots({},f,g,false,&tags);
    vector<int> asroot(field_size,-1);
    for(Word t=0;t<field_size;t++)asroot[square(t)^t]=t;
    vector<uint64_t> masks;
    for(Word t=0;t<field_size;t++){
        Word a=f[2]^product(t,g[2]),b=f[1]^product(t,g[1]),c=f[0]^product(t,g[0]);
        if(!a||!b)continue;
        Word s=product(b,inverse(a)),n=product(c,inverse(a));
        if(asroot[product(n,inverse(square(s)))]<0)masks.push_back(quartic(s,n));
    }
    auto sorted=masks;
    sort(sorted.begin(),sorted.end());
    require(masks.size()==524287&&adjacent_find(sorted.begin(),sorted.end())==sorted.end(),
            "repeated or missing sextic quartic");
    write(work/"sextic.circles",tags);
    write(work/"sextic.masks",masks);
}
// Independently multiply the selected matrix and return the two scalar moment streams.
void moments(const fs::path& work,int count) {
    const auto ptr=read<Word>(work/"sq.ptr"), cols=read<Word>(work/"sq.col"),
               diagonal=read<Word>(work/"sq.diag"), probe=read<Word>(work/"sq.probe"),
               target=read<Word>(work/"target.cols");
    auto v=read<Word>(work/"sq.rhs");
    size_t n=v.size();
    require(n==262144&&ptr.size()==n+1&&ptr.back()==cols.size()&&diagonal.size()==n&&probe.size()==n&&
            target.size()==241&&count>=0&&count<=2*int(n),"incorrect moment inputs");
    vector<Word> next(n),sequence;
    for(size_t i=0;i<n;i++)v[i]=uint64_t(v[i])*diagonal[i]%p;
    for(int j=0;j<count;j++){
        uint64_t ordinary=0,cubic=0;
        for(size_t i=0;i<n;i++)ordinary+=uint64_t(probe[i])*v[i];
        for(Word col:target)cubic+=v[col];
        sequence.push_back(ordinary%p);sequence.push_back(cubic%p);
#pragma omp parallel for schedule(static)
        for(size_t i=0;i<n;i++){
            Word sum=0;
            for(Word k=ptr[i];k<ptr[i+1];k++)sum+=v[cols[k]];
            next[i]=uint64_t(sum)*diagonal[i]%p;
        }
        v.swap(next);
    }
    write(work/"cpu-moments.bin",sequence);
}

int main(int argc,char** argv) {
    try{if(argc==3&&string(argv[1])=="--sextic-census"){sextic_census(argv[2]);return 0;}
        if(argc==4&&string(argv[1])=="--moments"){moments(argv[2],stoi(argv[3]));return 0;}
        require(argc==4||argc==5,"usage: selected-rows scalar-logs work-directory [wide-logs]");
        build(read<Word>(argv[1]),read<Scalar>(argv[2]),argv[3],argc==5?read<Digits>(argv[4]):vector<Digits>());}
    catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
}
