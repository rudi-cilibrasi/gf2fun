// Check degree-12290 norms against their reported degree-1229 common-field elements.
// Build with g++ -O3 -std=c++17 check_1229_height_two_gauss_bridge.cpp -lntl.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace NTL;

static GF2X binary(const ZZ &v) {
    if (v < 0) throw std::runtime_error("negative field mask");
    std::vector<unsigned char> buffer(std::max(1L,NumBytes(v)));
    BytesFromZZ(buffer.data(),v,buffer.size());
    return GF2XFromBytes(buffer.data(),buffer.size());
}

int main() {
    try {
        ZZ modulus, theta, common, period, reference;
        int count;
        if (!(std::cin >> modulus >> theta >> common >> period >> reference >> count) || count != 14)
            throw std::runtime_error("invalid model or norm count");
        const GF2XModulus f(binary(modulus));
        const GF2X g = binary(common);
        if (deg(f)!=12290 || CompMod(binary(reference),g,f)!=binary(period))
            throw std::runtime_error("incorrect period embedding");
        std::array<GF2X,10> x, scalars;
        x[0] = GF2X(1,1);
        scalars[0] = binary(theta);
        for (int j=1;j<10;j++) {
            x[j]=x[j-1];
            for (int k=0;k<1229;k++) SqrMod(x[j],x[j],f);
            scalars[j]=scalars[j-1];
            for (int k=0;k<9;k++) SqrMod(scalars[j],scalars[j],f);
        }
        for (int i=0;i<count;i++) {
            int degree;
            ZZ mask;
            if (!(std::cin >> mask >> degree) || degree<1 || degree>32)
                throw std::runtime_error("invalid place or degree");
            std::vector<ZZ> coefficients(degree+1);
            for (auto &v:coefficients)
                if (!(std::cin>>v) || v<0 || v>=1024) throw std::runtime_error("invalid scalar");
            GF2X norm(1);
            for (int j=0;j<10;j++) {
                GF2X value;
                for (int k=degree;k>=0;k--)
                    value = MulMod(value,x[j],f)+CompMod(binary(coefficients[k]),scalars[j],f);
                norm=MulMod(norm,value,f);
            }
            if (norm!=CompMod(binary(mask),g,f))
                throw std::runtime_error("norm does not equal the common-field element");
        }
        std::string extra;
        if (std::cin>>extra) throw std::runtime_error("trailing data");
        std::cout<<"Verified the shared period and all 14 original-field norms.\n";
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
