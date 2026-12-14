// Exact interval proof for the coprime subfield split obstruction.
// The four entries in a box are measured in units of 1/N.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
using I = long long;
using namespace std;
constexpr I N = 8192;
struct Range { I lo, hi; };
Range operator-(Range x) { return {-x.hi,-x.lo}; }
Range operator-(Range x, Range y) { return {x.lo-y.hi,x.hi-y.lo}; }
I upper_abs(Range x) { return max(x.hi,-x.lo); }
I lower_abs(Range x) { return max({0LL,x.lo,-x.hi}); }
using Vec = array<Range,3>;
Vec operator-(Vec x, Vec y) { return {x[0]-y[0],x[1]-y[1],x[2]-y[2]}; }
Vec operator-(Vec x) { return {-x[0],-x[1],-x[2]}; }

// At the central shape the coordinate matrix is B/3. For each ordered
// basis modulo 4 find representatives with a small sum of maxima.
int central() {
    const auto B = [](int a,int b) {
        return array<int,3>{4*a+2*b,-2*a+2*b,-2*a-4*b};
    };
    int count = 0, worst = 0;
    for (int a=0;a<4;++a) for (int b=0;b<4;++b)
    for (int c=0;c<4;++c) for (int d=0;d<4;++d) {
        if ((a*d-b*c)%2 == 0) continue;
        int best = 100;
        for (int i=-3;i<=3;++i) for (int j=-3;j<=3;++j)
        for (int k=-3;k<=3;++k) for (int l=-3;l<=3;++l) {
            if ((i-a)%4 || (j-b)%4 || (k-c)%4 || (l-d)%4) continue;
            auto x=B(i,j), y=B(k,l);
            int h=0;
            for (int r=0;r<3;++r) h+=max({0,x[r],y[r]});
            best=min(best,h);
        }
        worst=max(worst,best);
        ++count;
    }
    if (count!=96 || worst!=10) abort();
    cout << count << " bases mod 4, maximum " << worst << "/3\n";
    return worst;
}

enum Reason { Reduced, Determinant, Central, Scalar, Single, Triple, Five, Split };
using Box = array<I,4>;
Reason check(Box z, I w, int omit) {
    auto [a,b,x,y]=z;
    if (2*b>a+w || x>a+w || y+b+2*w<a || x+y+2*w<a) return Reduced;
    I low=a*y+b*x, high=(a+w)*(y+w)+(b+w)*(x+w);
    if (low>2*N*N || 4*high<3*N*N) return Determinant;
    bool center=true;
    for (int j=0;j<4;++j) {
        I t=(j==0?4:2)*N;
        if (128*max(abs(3*z[j]-t),abs(3*(z[j]+w)-t))>3*N) center=false;
    }
    if (center) return Central;
    Range A{a,a+w}, B{b,b+w}, X{x,x+w}, Y{y,y+w};
    Vec u{A,-B,B-A}, v{X,Y,(-X)-Y}, r=u-v;
    for (auto p : {u,v,r}) {
        I total=0;
        for (int j=0;j<3;++j) if (j!=omit) total+=upper_abs(p[j]);
        if (total*N<low) return Single;
    }
    for (auto pair : {array<Vec,2>{u,v}, {u,-r}, {v,r}, {u,-v}}) {
        auto [p,q]=pair;
        I plus=0, minus=0, width=0;
        for (int j=0;j<3;++j) {
            I up=max({0LL,p[j].hi,q[j].hi}), down=max({0LL,-p[j].lo,-q[j].lo});
            plus+=up;
            minus+=down;
            if (j!=omit) width+=up+down;
        }
        if (min(plus,minus)<2*N-1) return Scalar;
        if ((width+3)*N<2*low) return Triple;
    }
    for (auto q : {v,r}) {
        bool separated=true;
        I width=0;
        for (int j=0;j<3;++j) if (j!=omit) {
            Range f=u[j], g=q[j];
            if (4*min({lower_abs(f),lower_abs(g),lower_abs(f-g),lower_abs(f-(-g))})<N)
                separated=false;
            width+=2*max(upper_abs(f),upper_abs(g));
        }
        if (separated && (width+100)*N<4*low) return Five;
    }
    return Split;
}

array<I,7> counts;
void visit(Box z, I w, int omit) {
    auto reason=check(z,w,omit);
    if (reason!=Split) { ++counts[reason]; return; }
    if (w==1) {
        cerr << "Unresolved " << omit;
        for (I x:z) cerr << ' ' << x;
        cerr << '\n';
        exit(1);
    }
    for (int mask=0;mask<16;++mask) {
        Box child=z;
        for (int k=0;k<4;++k) if (mask>>k&1) child[k]+=w/2;
        visit(child,w/2,omit);
    }
}

int main() {
    central();
    for (int j=0;j<3;++j) {
        counts.fill(0);
        for (I x : {0LL,N}) for (I y : {0LL,N}) visit({N,0,x,y},N,j);
        cout << "omit " << j;
        for (I x:counts) cout << ' ' << x;
        cout << '\n';
    }
}
