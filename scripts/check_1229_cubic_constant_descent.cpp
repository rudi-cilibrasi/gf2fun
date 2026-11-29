// Enumerate split septics in the binary q=256 model over F_(2^24).
// Build with c++ -O3 -std=c++17. The companion Python script drives the replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint32_t;
constexpr Word size = 1U << 24, order = size - 1, modulus = 0x100001b;
constexpr Word no_label = UINT32_MAX, label_count = 699252;
using Row = std::array<Word, 266>;

class Field {
public:
    std::vector<Word> power, logarithm;
    Field() : power(size), logarithm(size) {
        Word v = 1;
        for (Word e = 0; e < order; ++e) {
            if (!v || (v == 1 && e)) throw std::logic_error("nonprimitive field modulus");
            power[e] = v;
            logarithm[v] = e;
            v <<= 1;
            if (v & size) v ^= modulus;
        }
        if (v != 1) throw std::logic_error("invalid multiplicative period");
        power[order] = 1;
    }
    static Word add(Word a, Word b) { return a+b >= order ? a+b-order : a+b; }
    static Word sub(Word a, Word b) { return a>=b ? a-b : a+order-b; }
    static Word conjugate(Word e) { return ((e<<8)&order) | (e>>16); }
    static Word inverse_conjugate(Word e) { return (e>>8) | ((e<<16)&order); }
    Word ratio_log(Word a, Word b) const {
        if (!a || !b) throw std::logic_error("exceptional cross ratio");
        return sub(logarithm[a], logarithm[b]);
    }
    Word rational_map(Word e) const {
        Word twice = add(e,e);
        return power[add(twice,twice)] ^ power[add(twice,e)] ^ 1 ^ power[order-e] ^ power[order-twice];
    }
};

class Sources {
    const Field& f;
    std::vector<Word> head, next, orbit, slopes;
public:
    explicit Sources(const Field& field) : f(field), head(size), next(size), orbit(size,no_label) {
        const Word y0=2, y1=f.power[Field::conjugate(f.logarithm[y0])];
        for (Word i=0; i<order; ++i) {
            Word y=f.power[i], yq=f.power[Field::conjugate(i)];
            if (y==y0 || y==y1 || yq==y0 || yq==y1 || y==yq) continue;
            Word w=f.ratio_log(y^y0,y^y1), wq=f.ratio_log(yq^y0,yq^y1);
            Word s=f.power[Field::sub(wq,w)], value=f.power[w];
            next[value]=head[s];
            head[s]=value;
        }
        Word classes=0;
        orbit[0]=classes++;
        for (Word i=1; i<size; ++i) if (orbit[i]==no_label) {
            Word z=i;
            do {
                orbit[z]=classes;
                z=f.power[Field::add(f.logarithm[z],f.logarithm[z])];
            } while (z!=i);
            ++classes;
        }
        if (classes!=label_count) throw std::logic_error("incorrect binary orbit count");
        for (Word i=0; i<255; ++i) {
            Word t=f.power[i*(order/255)];
            slopes.push_back(f.ratio_log(t^y0,t^y1));
        }
        slopes.push_back(f.ratio_log(y0,y1)); // slope 0
        slopes.push_back(0);                 // infinity, with Y(infinity)=1
    }

    // Enumerate the ordinary finite incidences apart from the prescribed root t1.
    template<class Record> void scan(Word u1, Word v1, Record record) const {
        for (Word i=0; i<order; ++i) {
            Word u=f.power[Field::inverse_conjugate(i)], v=f.rational_map(i);
            if (u==u1 || u==v1 || v==u1 || v==v1 || u==v) continue;
            Word bu=f.ratio_log(u^u1,u^v1), bv=f.ratio_log(v^u1,v^v1);
            Word s=f.power[Field::sub(bv,bu)];
            for (Word w=head[s]; w; w=next[w])
                record(Field::sub(f.logarithm[w],bu),f.power[i]);
        }
    }

    void anchor(Word t1, const std::filesystem::path& outdir) const {
        if (!t1 || t1>=size) throw std::invalid_argument("invalid anchor");
        Word u1=f.power[Field::inverse_conjugate(f.logarithm[t1])], v1=f.rational_map(f.logarithm[t1]);
        if (u1==v1 || !v1) throw std::invalid_argument("degenerate anchor");
        std::vector<std::uint8_t> counts(size), extra;
        scan(u1,v1,[&](Word e, Word){ ++counts[e]; });
        if (*std::max_element(counts.begin(),counts.end())>6) throw std::logic_error("degree-seven bound failed");
        const auto n=std::count(counts.begin(),counts.end(),6);
        std::cout << "anchor " << t1 << ' ' << n << '\n';
        if (outdir.empty()) {
            int nsamples=0;
            for (Word v=1; v<size && nsamples<16; ++v) if (counts[f.logarithm[v]]==6) {
                std::cout << "sample " << t1 << ' ' << v << '\n';
                ++nsamples;
            }
            return;
        }
        std::vector<int> index(size,-1);
        std::vector<Row> rows;
        const bool rational_point=t1==12345 || t1==12346;
        if (rational_point) {
            extra.assign(size,0);
            Word b=f.ratio_log(1^u1,1^v1);
            for (Word s:slopes) {
                Word e=Field::sub(s,b);
                if (counts[e]==6) throw std::logic_error("eighth root at the rational point");
                if (counts[e]==5) extra[e]=1;
            }
        }
        for (Word e=0; e<order; ++e) {
            bool use_extra=rational_point && extra[e];
            if (counts[e]!=6 && !use_extra) continue;
            index[e]=static_cast<int>(rows.size());
            rows.emplace_back();
            Row& row=rows.back();
            row.fill(no_label);
            row[0]=e; row[1]=orbit[t1];
            if (use_extra) row[2]=orbit[1];
            std::size_t j=8;
            for (Word s:slopes) {
                Word h=f.power[Field::sub(s,e)];
                if (h==1) continue; // projective infinity contributes no linear factor
                Word num=f.power[Field::add(f.logarithm[v1],f.logarithm[h])]^u1;
                row[j++]=num ? orbit[f.power[f.ratio_log(num,1^h)]] : orbit[0];
            }
            if (j<264 || j>265) throw std::logic_error("incorrect subline length");
        }
        scan(u1,v1,[&](Word e,Word t){
            if (index[e]<0) return;
            auto& row=rows[index[e]];
            auto end=row.begin()+8, it=std::find(row.begin()+1,end,no_label);
            if (it==end) throw std::logic_error("unexpected additional compact root");
            *it=orbit[t];
        });
        std::ofstream ordinary(outdir/(std::to_string(t1)+".bin"),std::ios::binary);
        std::ofstream additional;
        if (rational_point) additional.open(outdir/("extra-"+std::to_string(t1)+".bin"),std::ios::binary);
        for (const auto& row:rows) {
            if (std::find(row.begin()+1,row.begin()+8,no_label)!=row.begin()+8)
                throw std::logic_error("missing compact root");
            auto& stream=rational_point && extra[row[0]] ? additional : ordinary;
            stream.write(reinterpret_cast<const char*>(row.data()),sizeof(row));
            if (!stream) throw std::runtime_error("could not write relation");
        }
    }
};

void match(const std::filesystem::path& dir) {
    std::vector<std::filesystem::path> files;
    for (Word t=12345; t<=12380; ++t) files.push_back(dir/(std::to_string(t)+".bin"));
    for (Word t:{12345U,12346U}) files.push_back(dir/("extra-"+std::to_string(t)+".bin"));
    std::vector<Word> seen(label_count,no_label), freq(label_count), columns;
    std::vector<int> weight(label_count);
    std::vector<bool> matched(label_count,false);
    std::uint64_t entries=0;
    Word nrows=0, rank=0;
    Row row{};
    for (const auto& path:files) {
        std::ifstream in(path,std::ios::binary);
        if (!in) throw std::runtime_error("missing matrix file");
        while (in.read(reinterpret_cast<char*>(row.data()),sizeof(row))) {
            columns.clear();
            for (std::size_t j=1; j<265; ++j) {
                Word v=row[j];
                if (!v || v==no_label) continue;
                if (v>=label_count) throw std::logic_error("invalid orbit label");
                if (seen[v]!=nrows) { seen[v]=nrows; weight[v]=0; columns.push_back(v); }
                weight[v]+=j<8 ? -256 : 1;
            }
            bool available=true;
            for (Word v:columns) if (weight[v]) {
                ++freq[v]; ++entries;
                if (available && !matched[v]) { matched[v]=true; available=false; ++rank; }
            }
            ++nrows;
        }
        if (!in.eof() || in.gcount()) throw std::runtime_error("incomplete matrix record");
    }
    std::cout << "matrix " << nrows << ' ' << entries << ' '
              << *std::min_element(freq.begin()+1,freq.end()) << ' ' << rank << '\n';
}
} // namespace

int main(int argc, char** argv) {
    try {
        if (argc==3 && std::string(argv[1])=="match") { match(argv[2]); return 0; }
        bool sample=argc==2 && std::string(argv[1])=="sample";
        if (!sample && (argc<4 || std::string(argv[1])!="collect"))
            throw std::invalid_argument("use sample, collect OUTPUT_DIRECTORY ANCHOR..., or match OUTPUT_DIRECTORY");
        Field field;
        Sources sources(field);
        if (sample) for (Word t:{12345U,12346U,12347U}) sources.anchor(t,{});
        else for (int i=3; i<argc; ++i) sources.anchor(std::stoul(argv[i]),argv[2]);
    } catch (const std::exception& error) { std::cerr << error.what() << '\n'; return 1; }
}
