#pragma once
// Pluecker test for a monic degree-four divisor of the compact quotient.
// Used for both irreducible quartics and cubic times linear divisors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
using namespace std;
using U = uint64_t;
constexpr int q = 1024;
int inv[q], sq[q], tr[q];
unsigned short mul[q][q];
inline int m(int a, int b) { return mul[a][b]; }
inline int get(U x, int i) { return (x >> (10 * i)) & 1023; }
inline U pack(int a, int b, int c, int d) {
  return (1ULL << 40) | (U(a) << 30) | (b << 20) | (c << 10) | d;
}
void init() {
  for (int a = 0; a < q; a++)
    for (int b = 0; b < q; b++) {
      int r = 0;
      for (int i = 9; i >= 0; --i) {
        r *= 2;
        if (r >= q)
          r ^= 0x409;
        if ((b >> i) & 1)
          r ^= a;
      }
      mul[a][b] = r;
      if (a == b)
        sq[a] = r;
      if (r == 1)
        inv[a] = b;
    }
  for (int a = 0; a < q; a++) {
    int x = a;
    for (int i = 0; i < 10; i++) {
      tr[a] ^= x;
      x = sq[x];
    }
    assert(tr[a] <= 1);
  }
}
using V = array<int, 6>;
int pf(const V &v) { return m(v[0], v[5]) ^ m(v[1], v[4]) ^ m(v[2], v[3]); }
int L[7][7];
void prepare() {
  int mat[7][14] = {};
  int h[4] = {246, 1, 1, 0}, w[4] = {6, 246, 1, 1}, x[4] = {0, 6, 0, 0};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      int *r = mat[i + j];
      r[0] ^= m(h[i], h[j]);
      r[1] ^= m(w[i], h[j]);
      r[2] ^= m(w[i], w[j]) ^ m(x[i], h[j]);
      r[3] ^= m(x[i], h[j]);
      r[4] ^= m(x[i], w[j]);
      r[5] ^= m(x[i], x[j]);
    }
  for (int i = 0; i < 7; i++)
    mat[i][7 + i] = 1;
  for (int i = 0; i < 6; i++) {
    int k = i;
    while (k < 7 && !mat[k][i])
      ++k;
    assert(k < 7);
    swap(mat[i], mat[k]);
    int t = inv[mat[i][i]];
    for (int &v : mat[i])
      v = m(t, v);
    for (int j = 0; j < 7; j++)
      if (i != j) {
        int s = mat[j][i];
        for (int k = 0; k < 14; k++)
          mat[j][k] ^= m(s, mat[i][k]);
      }
  }
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 7; j++)
      L[i][j] = mat[i][j + 7];
}
int pencil(U p) {
  int A[3][7] = {};
  for (int j = 0; j < 3; j++)
    for (int i = 0; i < 7; i++) {
      int x = L[i][j + 4];
      for (int k = 0; k < 4; k++)
        x ^= m(L[i][j + k], get(p, k));
      A[j][i] = x;
    }
  int h = 0;
  while (h < 3 && !A[h][6])
    ++h;
  if (h == 3)
    return 3;
  swap(A[h], A[2]);
  V x, y, z;
  for (int i = 0; i < 6; i++) {
    x[i] = m(A[0][i], A[2][6]) ^ m(A[2][i], A[0][6]);
    y[i] = m(A[1][i], A[2][6]) ^ m(A[2][i], A[1][6]);
    z[i] = x[i] ^ y[i];
  }
  int a = pf(x), c = pf(y), b = a ^ c ^ pf(z);
  if (!b)
    return a || c ? 1 : 3;
  return tr[m(m(a, c), inv[sq[b]])] ? 0 : 2;
}
