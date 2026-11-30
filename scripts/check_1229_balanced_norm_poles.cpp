// Compare original-field powers with signed Frobenius conjugates, and test
// the four known prime components at every pole norm. The Python driver
// supplies all data and verifies counts. Build with C++17, -O3, -fopenmp,
// -lntl -lgmp. Rows are decimal pairs (polynomial mask, full logarithm).
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace NTL;
using namespace std;
GF2X binary(const ZZ &z) {
  vector<unsigned char> b(NumBytes(z));
  BytesFromZZ(b.data(), z, b.size());
  return GF2XFromBytes(b.data(), b.size());
}
unsigned long fingerprint(const GF2X &a) { return IsZero(a) ? 0 : a.xrep[0]; }
struct FixedBase {
  ZZ modulus;
  vector<array<GF2X, 256>> table;
  FixedBase(const GF2X &g, const ZZ &m, const ZZ &n, const GF2XModulus &H)
      : modulus(m), table(NumBytes(m)) {
    auto v = PowerMod(g, n / m, H);
    for (auto &t : table) {
      t[0] = to_GF2X(1);
      for (int j = 1; j < 256; ++j)
        MulMod(t[j], t[j - 1], v, H);
      MulMod(v, t[255], v, H);
    }
  }
  GF2X power(const ZZ &e, const GF2XModulus &H) const {
    auto x = e % modulus;
    vector<unsigned char> buf(table.size());
    BytesFromZZ(buf.data(), x, buf.size());
    GF2X y(1);
    for (size_t i = 0; i < buf.size(); i++)
      if (buf[i])
        MulMod(y, y, table[i][buf[i]], H);
    return y;
  }
};
int main(int argc, char **argv) {
  if (argc > 3)
    return 2;
  ZZ fm, G, C, K;
  array<ZZ, 4> primes;
  int nt;
  cin >> fm >> G >> C >> K;
  for (auto &p : primes)
    cin >> p;
  cin >> nt;
  GF2XModulus F(binary(fm));
  GF2X g(1, 1);
  if (G != power2_ZZ(1229) - 1 || K * C != G || deg(F.val()) != 1229 ||
      nt != 40)
    return 2;
  vector<string> names;
  vector<array<GF2X, 4>> projected(nt);
  // Hash only selects a bucket. Compare the entire field element to lift a hit.
  struct Hit {
    int t, j, sign;
    GF2X value;
  };
  unordered_map<unsigned long, vector<Hit>> orbits;
  for (int t = 0; t < nt; t++) {
    string name;
    ZZ v;
    cin >> name >> v;
    names.push_back(name);
    auto target = binary(v);
    for (int i = 0; i < 4; ++i)
      projected[t][i] = PowerMod(target, G / primes[i], F);
    auto xx = PowerMod(target, K, F);
    if (t >= 7 && t < nt - 1) {
      if (IsOne(xx))
        throw runtime_error("trivial cofactor projection");
      const auto found = orbits.find(fingerprint(xx));
      if (found != orbits.end()) {
        for (const auto &h : found->second)
          if (h.t >= 7 && h.value == xx)
            throw runtime_error(
                "two residual products share a signed cofactor orbit");
      }
    }
    for (int sign : {1, -1}) {
      auto x = sign == 1 ? xx : InvMod(xx, F.val()), first = x;
      for (int j = 0; j < 1229; ++j) {
        orbits[fingerprint(x)].push_back({t, j, sign, x});
        SqrMod(x, x, F);
      }
      if (x != first)
        return 3;
    }
  }
  // With no bank argument only the target-to-target signed orbits are checked.
  if (argc == 1) {
    cout << "32 disjoint signed residual orbits\n";
    return 0;
  }
  // Project the entire numerical tables by fixed-base exponentiation.
  auto cc = FixedBase(g, C, G, F);
  vector<FixedBase> fixed;
  for (auto &p : primes)
    fixed.emplace_back(g, p, G, F);
  struct Row {
    ZZ mask, e;
  };
  for (int k = 1; k < argc; k++) {
    ifstream file(argv[k]);
    if (!file)
      throw runtime_error("cannot open logarithm bank");
    vector<Row> rows;
    ZZ m, e;
    while (file >> m >> e) {
      if (m <= 0 || e < 0 || e >= G)
        throw runtime_error("invalid logarithm row");
      rows.push_back({m, e});
    }
    if (!file.eof() || rows.size() != (k == 1 ? 52488U : 178163U))
      throw runtime_error("incomplete logarithm bank");
#pragma omp parallel for schedule(dynamic, 128)
    for (size_t i = 0; i < rows.size(); ++i) {
      auto &r = rows[i];
      GF2X z = cc.power(r.e, F);
      auto hit = orbits.find(fingerprint(z));
      if (hit != orbits.end())
        for (const auto &h : hit->second)
          if (z == h.value) {
#pragma omp critical
            cout << "H " << k << " " << r.mask << " " << names[h.t] << " "
                 << h.sign << " " << h.j << endl;
          }
      if (k == 1) {
        for (int j = 0; j < 4; ++j) {
          GF2X val = fixed[j].power(r.e, F);
          for (int t = 0; t < 7; ++t)
            if (val == projected[t][j]) {
#pragma omp critical
              cout << "P " << r.mask << " " << names[t] << " " << j << endl;
            }
        }
      }
    }
    cerr << "bank " << k << " masks " << rows.size() << " targets " << nt
         << endl;
  }
}
