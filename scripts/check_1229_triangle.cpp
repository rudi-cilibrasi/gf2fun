// c++ -O3 -std=c++17 check_1229_triangle.cpp
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
struct Sum {
    Int count;
    Wide total;
    void remove(const Sum& from, const Sum& before, Int prime) {
        count -= from.count-before.count;
        total -= (from.total-before.total)*prime;
    }
};
Sum initial(Int x) {return {x-1, Wide(x)*(x+1)/2-1};}
void print(Wide x) {
    if(x>=10) print(x/10);
    std::cout << int(x%10);
}
int main() {
    constexpr Int y=1LL<<29, n=1LL<<48, root=1LL<<24;
    std::vector<Sum> small(root+1), large(root+1);
    for(Int i=1;i<=root;++i) {
        small[i]=initial(i);
        large[i]=initial(n/i);
    }
    for(Int p=2;p<=root;++p) {
        Sum before=small[p-1];
        if(small[p].count==before.count) continue;
        Int last=std::min(root,n/(p*p));
        Int cut=std::min(last,root/p);
        for(Int i=1;i<=cut;++i) large[i].remove(large[i*p],before,p);
        for(Int i=cut+1;i<=last;++i) large[i].remove(small[n/(i*p)],before,p);
        for(Int i=root;i>=p*p;--i) small[i].remove(small[i/p],before,p);
    }
    if(large[root].count!=small[root].count || large[root].total!=small[root].total) return 1;
    Sum low=large[n/y];
    std::cout << low.count << ' ' << large[1].count << ' ';
    print(low.total);
    std::cout << ' ';
    print(large[1].total);
    std::cout << '\n';
    Wide sum=0;
    for(Int j=1;j<=n/y;++j) sum+=j*(large[j].total-low.total);
    print(sum);
    std::cout << '\n';
    for(Int i=1;i<=n/y;++i) {
        Int smooth=n/i;
        for(Int j=i;j<=n/y;j+=i) smooth-=large[j].count-low.count;
        std::cout << smooth << '\n';
    }
}
