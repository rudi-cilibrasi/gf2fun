// Classify low-height Frobenius maps over small fields for degree 1229.
// Build with C++17 and NTL. OpenMP is optional.
#include <NTL/GF2EX.h>
#include <NTL/GF2XFactoring.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int target = 1229;
using Map = std::pair<int, int>;

NTL::GF2X binary(int mask) {
    NTL::GF2X result;
    for (int i = 0; mask; mask >>= 1, ++i)
        if (mask & 1) NTL::SetCoeff(result, i);
    return result;
}

class Catalogue {
    int bits, size, q_bits, q, height, polynomial_count, modulus;
    std::vector<int> degree, translate, reverse, dilate, conjugate;
    std::vector<std::vector<int>> times, scale;
    std::vector<int> inverse;

    int coefficient(int f, int j) const { return (f >> (bits*j)) & (size-1); }

    int remainder(int a, int b) const {
        while (a && degree[a] >= degree[b]) {
            int c = times[coefficient(a, degree[a])][inverse[coefficient(b, degree[b])]];
            a ^= scale[c][b] << (bits*(degree[a]-degree[b]));
        }
        return a;
    }

    Map normalize(int a, int b) const {
        int c = inverse[coefficient(b, degree[b])];
        return {scale[c][a], scale[c][b]};
    }

    // Frobenius acts on the coefficients of the input projectivity.
    std::array<Map, 4> neighbours(int a, int b) const {
        return {normalize(translate[a]^translate[b], translate[b]),
                normalize(reverse[b], reverse[a]),
                normalize(scale[2][dilate[a]], dilate[b]),
                normalize(conjugate[a], conjugate[b])};
    }

    bool excludes(Map row) const {
        using namespace NTL;
        GF2E::init(binary(modulus));
        GF2EX parent;
        for (int j = 0; j <= height; ++j) {
            SetCoeff(parent, q*j, to_GF2E(binary(coefficient(row.first,j))));
            SetCoeff(parent, q*j+1, to_GF2E(binary(coefficient(row.second,j))));
        }
        GF2EX product(1);
        for (int i = 0; i < bits; ++i) {
            product *= parent;
            for (int j = 0; j <= deg(parent); ++j)
                SetCoeff(parent, j, sqr(coeff(parent,j)));
        }
        GF2X norm;
        for (int j = 0; j <= deg(product); ++j) {
            if (IsOne(coeff(product,j))) SetCoeff(norm,j);
            else if (!IsZero(coeff(product,j))) throw std::logic_error("nonbinary norm");
        }
        GF2XModulus field(norm);
        GF2X x;
        SetX(x);
        GF2X residue = x;
        for (int j = 0; j < bits*target; ++j) SqrMod(residue,residue,field);
        GF2X candidates = GCD(residue+x,norm);
        return candidates == GCD(candidates, GF2X(size,1)+x);
    }

  public:
    Catalogue(int s, int frobenius_bits = 9, int map_height = 3)
        : bits(s), size(1<<s), q_bits(frobenius_bits), q(1<<q_bits), height(map_height),
          polynomial_count(1<<((height+1)*s)), modulus(s==3 ? 11 : 7),
          degree(polynomial_count,-1), translate(polynomial_count), reverse(polynomial_count),
          dilate(polynomial_count), conjugate(polynomial_count),
          times(size,std::vector<int>(size)), scale(size,std::vector<int>(polynomial_count)),
          inverse(size) {
        for (int i = 0; i < size; ++i) for (int j = 0; j < size; ++j) {
            int a=i, b=j, v=0;
            while (b) {
                if (b&1) v ^= a;
                b >>= 1;
                a <<= 1;
                if (a&size) a ^= modulus;
            }
            times[i][j]=v;
            if (v==1) inverse[i]=j;
        }
        int theta_q=2;
        for (int j=0; j<q_bits; ++j) theta_q=times[theta_q][theta_q];
        for (int f=0; f<polynomial_count; ++f) {
            int factor=1;
            for (int i=0; i<=height; ++i) {
                int c=coefficient(f,i);
                if (c) degree[f]=i;
                for (int j=0; j<=i; ++j)
                    if ((i&j)==j) translate[f]^=c<<(bits*j);
                reverse[f]^=c<<(bits*(height-i));
                conjugate[f]^=times[c][c]<<(bits*i);
                dilate[f]^=times[c][factor]<<(bits*i);
                factor=times[factor][inverse[theta_q]];
                for (int k=0; k<size; ++k) scale[k][f]^=times[k][c]<<(bits*i);
            }
        }
    }

    void verify(long expected_maps, int expected_orbits, int expected_hits = 0) const {
        std::vector<bool> seen(polynomial_count*polynomial_count);
        std::vector<Map> representatives;
        long count=0;
        for (int b=1; b<polynomial_count; ++b) {
            if (coefficient(b,degree[b])!=1) continue;
            for (int a=1; a<polynomial_count; ++a) {
                int index=b*polynomial_count+a;
                if (seen[index] || std::max(degree[a],degree[b])!=height) continue;
                int first=a, second=b;
                while (second) {
                    int next=remainder(first,second);
                    first=second;
                    second=next;
                }
                if (degree[first]) continue;
                representatives.emplace_back(a,b);
                std::vector<Map> orbit{{a,b}};
                seen[index]=true;
                for (size_t j=0; j<orbit.size(); ++j) {
                    for (Map next : neighbours(orbit[j].first,orbit[j].second)) {
                        int label=next.second*polynomial_count+next.first;
                        if (!seen[label]) {
                            seen[label]=true;
                            orbit.push_back(next);
                        }
                    }
                }
                count+=orbit.size();
            }
        }
        if (count!=expected_maps || int(representatives.size())!=expected_orbits)
            throw std::logic_error("rational-map orbit count failed");
        std::vector<unsigned char> hits(representatives.size());
        #pragma omp parallel for schedule(dynamic)
        for (int j=0; j<expected_orbits; ++j)
            hits[j] = !excludes(representatives[j]);
        int found = std::count(hits.begin(), hits.end(), 1);
        if (found != expected_hits) throw std::logic_error("unexpected number of degree-1229 classes");
        std::cout << "F" << size << " checked " << count << " height-" << height
                  << " maps in " << expected_orbits << " classes. " << found
                  << " classes with a degree-1229 factor.\n";
        for (int j=0; j<expected_orbits; ++j)
            if (hits[j]) std::cout << representatives[j].first << ' ' << representatives[j].second << '\n';

    }
};
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--q512-quartic") {
        Catalogue(2,9,4).verify(245760,2113,2);
        return 0;
    }
    if (argc == 2 && std::string(argv[1]) == "--q256-quintic") {
        Catalogue(2,8,5).verify(3932160,33003,31);
        return 0;
    }
    if (argc != 1) throw std::invalid_argument("expected --q512-quartic, --q256-quintic or no argument");
    Catalogue(2).verify(15360,147);
    Catalogue(3).verify(2064384,1396);
}
