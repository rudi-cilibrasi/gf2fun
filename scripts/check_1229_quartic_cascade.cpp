// Two-way reductions through the quartic pullback tree.
#include "pencil_1229.hpp"
#include <cstdio>
#include <cstring>
#include <unordered_set>
#include <vector>

inline U sib(U p) {
  int a = get(p, 3), b = get(p, 2), c = get(p, 1), d = get(p, 0);
  return pack(a, a ^ b, a ^ c, 1 ^ a ^ b ^ c ^ d);
}
inline U image(U p) {
  int a = get(p, 3), b = get(p, 2), c = get(p, 1), d = get(p, 0);
  int l = 1 ^ a ^ b, k = 1 ^ a ^ b ^ c;
  int A = a ^ sq[a], B = sq[l] ^ k ^ m(l, a), C = m(l, k) ^ m(d, a) ^ sq[k],
      D = sq[d] ^ m(d, k);
  int v = 246, u = 6;
  int h3 = A, h2 = B ^ m(v, A), h1 = C ^ m(sq[v], A),
      h0 = D ^ m(v, C ^ m(v, h2)) ^ sq[sq[v]];
  assert(h0);
  return pack(m(inv[h0], m(u, h1)), m(inv[h0], m(sq[u], h2)),
              m(inv[h0], m(m(sq[u], u), h3)), m(inv[h0], sq[sq[u]]));
}
// Compute the two inverse places by solving z^2+z=Y in the quartic.
using F = array<int, 4>;
F add(F x, F y) {
  for (int i = 0; i < 4; i++)
    x[i] ^= y[i];
  return x;
}
struct Extension {
  F p, y5, y6;
  F shift(F x) const {
    return {m(x[3], p[0]), m(x[3], p[1]) ^ x[0], m(x[3], p[2]) ^ x[1],
            m(x[3], p[3]) ^ x[2]};
  }
  F square(F x) const {
    F r = {sq[x[0]], 0, sq[x[1]], 0};
    for (int i = 0; i < 4; i++)
      r[i] ^= m(p[i], sq[x[2]]) ^ m(y6[i], sq[x[3]]);
    return r;
  }
  F times(F x, F y) const {
    F r = {};
    for (int j = 3; j >= 0; --j) {
      r = shift(r);
      for (int i = 0; i < 4; i++)
        r[i] ^= m(x[i], y[j]);
    }
    return r;
  }
};
int trace_one;
U child(U parent) {
  int u = 6, v = 246, k = inv[get(parent, 0)];
  int a = m(k, m(u, get(parent, 1))), b = m(k, m(sq[u], get(parent, 2)));
  if (tr[a])
    return 0;
  int c = m(k, m(m(u, sq[u]), get(parent, 3))), d = m(k, sq[sq[u]]);
  // Reciprocal substitution and translation by v give the polynomial of Y.
  Extension f{};
  f.p = {d ^ m(v, c ^ m(v, b ^ m(v, a))) ^ sq[sq[v]], c ^ m(sq[v], a),
         b ^ m(v, a), a};
  f.y5 = f.shift(f.p);
  f.y6 = f.shift(f.y5);
  F y = {0, 1, 0, 0}, z = {}, lambda = {}, partial = {};
  // Trace Y = a, trace Y^3 = a^3+ab+f.p[1].
  lambda[a ? 1 : 3] = m(trace_one, inv[a ? a : f.p[1]]);
  for (int i = 0; i < 40; i++) {
    if (i)
      z = add(z, f.times(lambda, partial));
    partial = add(partial, y);
    lambda = f.square(lambda);
    y = f.square(y);
  }
  assert(add(f.square(z), z) == F({0, 1, 0, 0}));
  // Solve Y^2+lY+d0+z*(A*Y+k0)=0 to recover the child.
  auto yz = f.shift(z);
  int det = m(yz[2], z[3]) ^ m(yz[3], z[2]);
  assert(det);
  int A = m(z[3], inv[det]), k0 = m(yz[3], inv[det]);
  int l = m(A, yz[1]) ^ m(k0, z[1]), d0 = m(A, yz[0]) ^ m(k0, z[0]);
  U r = pack(A, 1 ^ l ^ A, k0 ^ l, d0);
  assert(r != sib(r) && image(r) == parent && image(sib(r)) == parent);
  return r;
}
constexpr int fail = 100;
unordered_set<U> stops;
bool known(U v) {
  return v == sib(v) || pencil(v) != 0 || (!stops.empty() && stops.count(v));
}
// A failure must terminate at an actual unsolved leaf. Depth exhaustion
// aborts the verification rather than recording a failure.
int down(U v, int depth = 0) {
  assert(depth < 80);
  if (known(v))
    return 0;
  U c = child(v);
  if (!c)
    return fail;
  int a = down(c, depth + 1);
  if (a == fail)
    return fail;
  int b = down(sib(c), depth + 1);
  return b == fail ? fail : 1 + max(a, b);
}
// Return the depth of a derivation, or the first known ancestor with
// its distance and a bitmap of the open side branches on the path.
struct Row {
  U ancestor, open;
};
Row classify(U v) {
  int r = down(v);
  if (!r)
    return {0, 0};
  U w = v, mask = 0;
  int d = 0, cost = 0;
  while (!known(w)) {
    assert(d < 63);
    int side = down(sib(w));
    if (side == fail)
      mask |= U(1) << d;
    else
      cost = max(cost, d + 1 + side);
    w = image(w);
    d++;
    if (r != fail && (mask || d >= r))
      return {U(r), 0};
  }
  if (!mask)
    return {U(min(cost, r)), 0};
  assert(r == fail);
  return {w | (U(d) << 44), mask};
}
int main(int argc, char **argv) {
  if (argc >= 3 && !strcmp(argv[1], "--stops")) {
    FILE *file = fopen(argv[2], "rb");
    assert(file);
    U v;
    while (fread(&v, sizeof(v), 1, file))
      stops.insert(v);
    assert(feof(file));
    fclose(file);
    argc -= 2;
    argv += 2;
  }
  assert(argc == 1 || (argc == 2 && !strcmp(argv[1], "info")));
  init();
  prepare();
  for (int i = 1; i < q; i++)
    if (tr[i]) {
      trace_one = i;
      break;
    }
  U p;
  vector<U> places;
  while (fread(&p, sizeof(p), 1, stdin))
    places.push_back(p);
  vector<Row> result(places.size());
#pragma omp parallel for schedule(dynamic, 1024)
  for (int i = 0; i < (int)places.size(); i++) {
    U v = places[i];
    assert((v >> 40) == 1);
    result[i] = argc == 1 ? classify(v) : Row{image(v), U(down(v))};
  }
  fwrite(result.data(), sizeof(Row), result.size(), stdout);
}
