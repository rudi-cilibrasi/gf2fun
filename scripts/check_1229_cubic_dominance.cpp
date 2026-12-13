// Find the first z for which P(X)(X+z) divides a cubic pencil quotient.
#include "pencil_1229.hpp"
#include <cstdio>

int main() {
  init();
  prepare();
  constexpr int limit = 29;
  long long count[limit+1] = {};
#pragma omp parallel for schedule(dynamic) reduction(+:count)
  for (int a = 0; a < q; ++a)
    for (int b = 0; b < q; ++b) {
      bool reducible[q] = {};
      for (int x = 0; x < q; ++x)
        reducible[m(x, b ^ m(x, x ^ a))] = true;
      for (int c = 0; c < q; ++c) {
        if (reducible[c]) continue;
        int z = 0;
        for (; z < limit; ++z)
          if (pencil(pack(a ^ z, b ^ m(a,z), c ^ m(b,z), m(c,z)))) break;
        ++count[z];
        if (z >= 27)
          std::fprintf(stderr, "%d %d %d %d\n",a,b,c,z);
      }
    }
  for (int i = 0; i <= limit; ++i)
    std::printf("%lld\n",count[i]);
}
