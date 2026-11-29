// C++17 and NTL. The Python driver supplies the checked common field and 13 points.
#include <NTL/GF2E.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using namespace NTL;
using namespace std;
constexpr int n = 1229;

static void require(bool ok, const char* reason) {
    if (!ok) throw runtime_error(reason);
}
static GF2X binary(const ZZ& bits) {
    require(bits >= 0, "negative field coordinate");
    vector<unsigned char> bytes(max(1L, NumBytes(bits)));
    BytesFromZZ(bytes.data(), bits, bytes.size());
    return GF2XFromBytes(bytes.data(), bytes.size());
}
static ZZ bits(const GF2E& value) {
    array<unsigned char,154> bytes;
    BytesFromGF2X(bytes.data(), rep(value), bytes.size());
    return ZZFromBytes(bytes.data(),bytes.size());
}
struct Point {
    GF2E x, y;
    bool infinity = true;
};
static bool equal(const Point& p, const Point& q) {
    return p.infinity == q.infinity && (p.infinity || (p.x == q.x && p.y == q.y));
}
struct Curve {
    int a1, a2, a3, a4, a6;
    Point negative(Point p) const {
        if (!p.infinity) p.y += a1*p.x + a3;
        return p;
    }
    bool contains(const Point& p) const {
        return p.infinity || sqr(p.y) + a1*p.x*p.y + a3*p.y ==
            p.x*sqr(p.x) + a2*sqr(p.x) + a4*p.x + a6;
    }
    // If present, slope receives the monic-y line for a nonvertical chord.
    // Identity and vertical chords have no contribution to the quadratic pairing.
    Point add(const Point& p, const Point& q, GF2E* slope=nullptr) const {
        if (p.infinity) return q;
        if (q.infinity) return p;
        GF2E lambda;
        if (p.x == q.x) {
            GF2E den = a1*p.x+a3;
            if (p.y != q.y || IsZero(den)) return {};
            lambda = (sqr(p.x)+a1*p.y+a4)/den;
        } else {
            lambda = (p.y+q.y)/(p.x+q.x);
        }
        if (slope) *slope = lambda;
        GF2E x = sqr(lambda)+a1*lambda+a2+p.x+q.x;
        return {x,(lambda+a1)*x+p.y+lambda*p.x+a3,false};
    }
    Point multiply(const Point& p, const ZZ& k) const {
        require(k>=0,"negative scalar");
        Point v;
        for (long j=NumBits(k)-1;j>=0;--j) {
            v=add(v,v);
            if (bit(k,j)) v=add(v,p);
        }
        return v;
    }
};
static Point frobenius(Point p) {
    if (!p.infinity) { p.x=sqr(p.x); p.y=sqr(p.y); }
    return p;
}
// a + b*w, where w^2+w+1=0 and w^(2^1229)=w+1.
struct Quadratic { GF2E a,b; };
static Quadratic square(const Quadratic& z) {
    GF2E s=sqr(z.b);
    return {sqr(z.a)+s,s};
}
static Quadratic times(const Quadratic& z,const Quadratic& t) {
    GF2E ac=z.a*t.a, bd=z.b*t.b;
    return {ac+bd,(z.a+z.b)*(t.a+t.b)+ac};
}
static Quadratic power(const Quadratic& z,const ZZ& k) {
    Quadratic v{to_GF2E(1),to_GF2E(0)};
    for (long j=NumBits(k)-1;j>=0;--j) {
        v=square(v);
        if(bit(k,j)) v=times(v,z);
    }
    return v;
}
static bool one(const Quadratic& z) { return IsOne(z.a) && IsZero(z.b); }
static Quadratic pairing(const Curve& curve,const Point& p,const ZZ& h) {
    // Miller f_{h,P}(tau P) modulo H*. All fixed-field factors cancel against
    // the conjugate when taking f(tau P)/f(-tau P).
    Quadratic v{to_GF2E(1),to_GF2E(0)};
    const GF2E qx=p.x+1, qy=p.y+p.x;
    Point r=p;
    auto line = [&](const Point& t) {
        GF2E slope;
        Point next=curve.add(r,t,&slope);
        if (!r.infinity && !t.infinity && !next.infinity) {
            GF2E constant=qy+r.y+slope*(qx+r.x);
            v=times(v,{constant,to_GF2E(1)});
        }
        r=next;
    };
    for (long k=NumBits(h)-2;k>=0;--k) {
        v=square(v); line(r);
        if (bit(h,k)) line(p);
    }
    require(r.infinity,"invalid Miller divisor");
    GF2E norm=sqr(v.a)+v.a*v.b+sqr(v.b);
    require(!IsZero(norm),"vanishing Miller value");
    Quadratic z=square(v);
    return {z.a/norm,z.b/norm};
}

struct Row {
    int id, parameter;
    char type;
    Curve curve;
    Point p;
    ZZ order;
    vector<ZZ> factors;
    vector<Point> projection;
};

static void sum_census(const vector<Row>& rows) {
    array<long long,16> positives{}, negatives{}, diagonal{};
    vector<const Row*> selected;
    for (const auto& row:rows)
        if(row.type=='S' && row.parameter==0) selected.push_back(&row);
    require(selected.size()==8,"incorrect trace-zero points");
    for (const Row* b:selected) {
        auto orbit=b->projection;
        for (int j=0;j<n;++j) {
            for (const Row* a:selected) {
                int plus=0, minus=0;
                for (int t=0;t<4;++t) {
                    if (equal(a->projection[t],orbit[t])) minus|=1<<t;
                    if (equal(a->projection[t],a->curve.negative(orbit[t]))) plus|=1<<t;
                }
                positives[plus]+=n; negatives[minus]+=n;
                if (!j && a==b) diagonal[plus]+=n;
            }
            for(Point& p:orbit) p=frobenius(p);
        }
        for(size_t i=0;i<orbit.size();++i)
            require(equal(orbit[i],b->projection[i]),"incomplete projected orbit");
    }
    for (int k=0;k<16;++k) {
        require((positives[k]+diagonal[k])%2==0,"asymmetric sum count");
        cout<<"counts "<<k<<" "<<(positives[k]+diagonal[k])/2<<" "<<negatives[k]<<"\n";
    }
}
int main() {
    try {
        ZZ modulus;
        int count;
        require(bool(cin>>modulus>>count)&&count==13,"invalid input header");
        GF2X f=binary(modulus);require(deg(f)==n,"wrong field degree");GF2E::init(f);
        vector<Row> rows;
        map<pair<char,long>,Point> references;
        for(int i=0;i<count;++i) {
            Row row;ZZ x,y;int size;
            require(bool(cin>>row.id>>row.type>>row.parameter>>x>>y>>row.order>>size),"missing input");
            bool ordinary=row.type=='O';
            require((ordinary||row.type=='S')&&(row.parameter==0||row.parameter==1),"bad curve");
            row.curve={int(ordinary),ordinary?row.parameter:0,int(!ordinary),ordinary?0:row.parameter,int(ordinary)};
            Curve curve=row.curve;
            row.p={to_GF2E(binary(x)),to_GF2E(binary(y)),false};
            require(curve.contains(row.p) && curve.multiply(row.p,row.order).infinity,"wrong curve or group order");
            ZZ h=row.order;
            for(int j=0;j<size;++j) {
                ZZ p;long log;
                require(bool(cin>>p>>log) && p>1 && row.order%p==0,"incorrect component");
                row.factors.push_back(p);
                auto v=curve.multiply(row.p,row.order/p);
                row.projection.push_back(v);
                if (p==4) require(!row.curve.add(v,v).infinity,"short 4-primary component");
                cout<<"component "<<row.id<<" "<<p<<" "<<!v.infinity<<"\n";
                if(v.infinity) h/=p;
                if(log>=0) {
                    long small=conv<long>(p);
                    char type=ordinary?'O':(row.parameter?'A':'S');
                    auto& base=references[{type,small}];
                    if(base.infinity && !v.infinity) base=v;
                    require(log<small && equal(curve.multiply(base,ZZ(log)),v),"incorrect component logarithm");
                }
            }
            if(row.type=='S') {
                ZZ product(1);
                for(auto& p:row.factors) product*=p;
                require(product==row.order,"incomplete supersingular factorization");
                if(!row.parameter) {
                    auto z=pairing(curve,row.p,h);
                    require(one(power(z,h)),"incorrect pairing order multiple");
                    for(auto& p:row.factors)
                        if(h%p==0) require(!one(power(z,h/p)),"lost pairing prime");
                    cout<<"pairing "<<row.id<<" "<<bits(z.a)<<" "<<bits(z.b)<<"\n";
                } else {
                    auto q=curve.add(row.p,frobenius(row.p));
                    require(!q.infinity && q.x==row.p.x+1 && q.y==row.p.y+row.p.x,"incorrect Frobenius translate");
                    auto twice=curve.add(q,frobenius(q));
                    require(equal(twice,curve.negative(row.p)),"incorrect order-four operator");
                }
            } else {
                ZZ known(1);
                for(auto& p:row.factors) known*=p;
                require(!curve.multiply(row.p,known).infinity,"empty residual component");
            }
            rows.push_back(row);
        }
        sum_census(rows);
    } catch (exception const& e) {
        cerr<<e.what()<<'\n'; return 1;
    }
}
