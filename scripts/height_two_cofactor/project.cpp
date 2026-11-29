#include <iostream>
#include <vector>
#include <stdexcept>
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
using namespace NTL;
GF2X mask(ZZ z){std::vector<unsigned char>b(std::max(1L,NumBytes(z)));BytesFromZZ(b.data(),z,b.size());return GF2XFromBytes(b.data(),b.size());}
int main(){ZZ m,w,C,e;if(!(std::cin>>m>>w>>C>>e)||C<=1||e<0||e>=C)return 2;
 GF2XModulus F(mask(m));GF2X theta=mask(w),x(1,1),xp(1),p;
 if(deg(F)!=12290||(power2_ZZ(1229)-1)%C!=0)return 3;
 for(int i=0;i<5;i++){int v;if(!(std::cin>>v)||v<0||v>=1024)return 4;GF2X c;
  for(int j=9;j>=0;j--){c=MulMod(c,theta,F);if((v>>j)&1)c+=1;}p+=MulMod(c,xp,F);xp=MulMod(xp,x,F);}
 ZZ h=(power2_ZZ(12290)-1)/C;GF2X anchor=PowerMod(x,2*h,F),target=PowerMod(p,h,F);
 if(IsOne(anchor)||PowerMod(anchor,e,F)!=target)return 5;
 std::cout<<"Original-field anchor's asserted power equals the projected Seroussi quartic norm.\n";
}
