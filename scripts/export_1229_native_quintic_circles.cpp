// Regenerate the native (12,55) circle matrix, little-endian uint32 entries.
// Build with C++17 and NTL. The sole argument is the output file prefix.
#define main terminal_census_main
#include "degree_1229_terminal_census.cpp"
#undef main
#include <cstdint>

namespace {
int evaluate_binary(const Field& k, unsigned mask, int t) {
    int value=0;
    for(int i=31-__builtin_clz(mask);i>=0;i--)
        value=k.mul(value,t)^int((mask>>i)&1);
    return value;
}

// One representative of each possible compact root suffices. For finite t
// away from the poles, J(t)=0 gives c=t*r+bar(b)*r+b*t with r=U(t)/D(t).
// Requiring c in F_q is one F_q-linear equation on b.
template<class Visit>
void incidences(const Field& k, Visit visit) {
    int omega=2;
    while(!k.trace[omega])++omega;
    auto add=[&](int b,int c,int root,int weight) {
        if(k.trace[c])throw std::logic_error("nonreal c");
        if(c!=k.norm[b])visit(k.parameters(b,c),root,weight);
    };
    for(size_t id=0;id<k.reps.size();id++){
        int t=k.reps[id], weight=k.length[id];
        int num=evaluate_binary(k,12,t), den=evaluate_binary(k,55,t);
        if(!den){
            for(int c:k.real)add(k.bar[t],c,id,weight);
            continue;
        }
        int r=k.mul(num,k.inv(den)), g=k.mul(r,t), linear=t^k.bar[r];
        int x=k.trace[linear], y=k.trace[k.mul(linear,omega)], z=k.trace[g];
        auto value=[&](int b){return g^k.mul(r,k.bar[b])^k.mul(t,b);};
        if(!x&&!y){
            if(!z)for(int b=0;b<size;b++)add(b,value(b),id,weight);
            continue;
        }
        int base=x?k.mul(z,k.inv(x)):k.mul(omega,k.mul(z,k.inv(y)));
        int step=x?(omega^k.mul(y,k.inv(x))):1;
        int offset=value(base), slope=value(step)^g;
        for(int a:k.real)add(base^k.mul(a,step),offset^k.mul(a,slope),id,weight);
    }
    // The coefficient of T^6 is b. Infinity has norm label one.
    for(int c:k.real)add(0,c,-1,1);
}
void emit(std::ofstream& out,uint32_t v) {
    unsigned char bytes[4];
    for(unsigned j=0;j<4;j++)bytes[j]=v>>(8*j);
    out.write(reinterpret_cast<const char*>(bytes),4);
}
}
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    const std::string prefix=argv[1];
    const Field k;
    const size_t slots=k.reps.size()*q;
    std::vector<unsigned char> count(slots);
    incidences(k,[&](int row,int,int weight){count[row]+=weight;});
    std::vector<int> selected(slots,-1);
    struct Row {int b,c,orbit;};
    std::vector<Row> rows;
    std::array<long long,7> total{},orbits{};
    for(int b:k.reps)for(int c:k.real){
        if(c==k.norm[b])continue;
        int key=k.parameters(b,c);
        if(k.real[key%q]!=c)continue;
        int orbit=std::lcm(k.length[k.orbit[b]],k.length[k.orbit[c]]);
        int points=count[key]/orbit;
        if(count[key]%orbit || points>6)throw std::logic_error("bad projective root count");
        total[points]+=orbit;
        orbits[points]++;
        if(points==6){selected[key]=rows.size();rows.push_back({b,c,orbit});}
    }
    const std::array<long long,7> expected{386666545,393018570,205293506,62231645,23729140,710,1753132};
    if(total!=expected || rows.size()!=93298)throw std::logic_error("incorrect complete census");
    std::vector<std::vector<std::pair<int,int>>> hits(rows.size());
    incidences(k,[&](int row,int root,int weight) {
        if(selected[row]>=0)hits[selected[row]].emplace_back(root,weight);
    });
    std::ofstream labels(prefix+".labels",std::ios::binary),source(prefix+".source",std::ios::binary),
                  compact(prefix+".compact",std::ios::binary);
    for(size_t i=0;i<k.reps.size();i++)emit(labels,binary_minimal(k,k.reps[i],k.length[i]));
    for(size_t i=0;i<rows.size();i++){
        auto [b,c,length]=rows[i];
        int radius=k.exp[long(k.log[c^k.norm[b]])*(q/2)%period];
        for(int z:k.torus)emit(source,k.orbit[k.bar[b]^k.mul(radius,z)]);
        auto& points=hits[i];
        std::sort(points.begin(),points.end());
        unsigned n=0;
        for(size_t j=0;j<points.size();){
            int id=points[j].first,weight=0;
            do{weight+=points[j++].second;}while(j<points.size() && points[j].first==id);
            if(weight%length)throw std::logic_error("incorrect compact multiplicity");
            for(int j=0;j<weight/length;j++){emit(compact,uint32_t(id));n++;}
        }
        if(n!=6)throw std::logic_error("incomplete compact");
    }
    if(!labels||!source||!compact)throw std::runtime_error("cannot write matrix");
    for(int i=0;i<=6;i++)std::cout<<i<<" roots: "<<total[i]<<" circles, "<<orbits[i]<<" binary orbits\n";
    return 0;
}
