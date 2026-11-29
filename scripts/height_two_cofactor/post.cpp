#include <array>
#include <NTL/ZZ.h>
#include <NTL/GF2X.h>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace NTL;
using namespace std;
constexpr int q=1024,N=524800;
void check(bool flag,char const* s){if(!flag)throw runtime_error(s);}
GF2X binary(ZZ a){vector<unsigned char> v(max(1L,NumBytes(a)));BytesFromZZ(v.data(),a,v.size());return GF2XFromBytes(v.data(),v.size());}
vector<int> ints(istream& f,long k){vector<int>x(k);check(bool(f.read((char*)x.data(),4*k)),"truncated orbit coordinates");return x;}
int main(int argc,char**av){try{
 check(argc==3,"expected table and log files");ifstream f(av[1],ios::binary), logs(av[2],ios::binary);
 ZZ C,M,theta;check(bool(cin>>C>>M>>theta),"bad model");GF2XModulus F(binary(M));GF2X t(1,1),w=binary(theta),px,pow(1);
 for(int i=0;i<5;i++){int m;check(bool(cin>>m),"bad quartic");GF2X c;for(int j=9;j>=0;j--){c=MulMod(c,w,F);if((m>>j)&1)c+=1;}px+=MulMod(pow,c,F);pow=MulMod(pow,t,F);}
 ZZ e;check(bool(cin>>e),"no log");const ZZ group=power2_ZZ(12290)-1;check(group%C==0,"modulus does not divide group");GF2X base=PowerMod(t,2*(group/C),F);
 check(PowerMod(px,group/C,F)==PowerMod(base,e,F)&&!IsOne(base),"original field identity");
 auto lab=ints(f,N),child=ints(f,2*(N+1)),all=ints(f,698021),compact=ints(f,3*698021);
 vector<ZZ>v(N+1),weight(N),bins(q);unsigned char bytes[120];
 for(int i=0;i<N;i++){check(bool(logs.read((char*)bytes,120)),"short log");v[i]=ZZFromBytes(bytes,120);check(v[i]<C,"noncanonical log");weight[i]=lab[i]<q?v[i]:v[i]*2;}
 check(logs.peek()==EOF&&f.peek()==EOF&&IsOne(v[0]),"bad archive");
 const ZZ poles=v[child[2*N]]+v[child[2*N+1]];
 int pulls=0;
 for(int i=0;i<N;i++)if(child[2*i]>=0){check((v[i]+q*(poles-v[child[2*i]]-v[child[2*i+1]]))%C==0,"failed pullback");pulls++;}
 array<int,q> m{};
 int pos=0;
 for(int b=0;b<q;b++){
  for(int s=0;s<q;s++){int a=s,z=0;for(int j=0;j<10;j++){if((b>>j)&1)z^=a;a<<=1;if(a&q)a^=0x409;}m[s]=z;clear(bins[s]);}
  for(int i=0;i<N;i++){int y=(lab[i]%q)^m[lab[i]/q];add(bins[y],bins[y],weight[i]);}
  while(pos<int(all.size())&&all[pos]/q==b){int k=3*pos;
   check((bins[all[pos]%q]+q*(poles-v[compact[k]]-v[compact[k+1]]-v[compact[k+2]]))%C==0,"failed split circle");pos++;}
 }
 check(pulls==262656&&pos==698021,"wrong row count");cout<<"Verified 262656 pullbacks, 698021 split circles and the original-field cofactor projection of the Seroussi j=643 quartic.\n";
}catch(exception const&e){cerr<<e.what()<<endl;return 1;}}
