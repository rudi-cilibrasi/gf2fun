#include "cubic_secants_1229.hpp"
static int dual[q];
static void walsh(int *a) {
  for (int d = 1; d < q; d *= 2)
    for (int i = 0; i < q; i += 2 * d)
      for (int j = i; j < i + d; ++j) {
        int x = a[j], y = a[j + d];
        a[j] = x + y;
        a[j + d] = x - y;
      }
}
// At (a,b) count all marked lines b=m*a+n.
static void radon(vector<int> &lines) {
  vector<int> tmp(N);
  for (int m = 0; m < q; m++)
    walsh(&lines[m * q]);
  for (int s = 0; s < q; s++) {
    int *row = &tmp[s * q];
    for (int m = 0; m < q; m++)
      row[m] = lines[m * q + dual[s]];
    walsh(row);
  }
  for (int a = 0; a < q; a++) {
    int *row = &lines[a * q];
    for (int s = 0; s < q; s++)
      row[dual[s]] = tmp[s * q + dual[mul(s, a)]];
    walsh(row);
    for (int b = 0; b < q; b++) {
      assert(row[b] % q == 0);
      row[b] /= q;
    }
  }
}

using Stats = array<long long, 7>;
using Lists = array<vector<int>, q + 1>;
static Stats stats(const Data &d, const vector<int> &rest) {
  vector<int> lines(N);
  int expected = count_lines(d, 0, &lines);
  vector<int> owner(N, -1);
  for (int x : rest) {
    int a = x / q, b = x % q;
    for (int m = 0; m < q; m++) {
      int i = m * q + (b ^ mul(m, a));
      if (lines[i]) {
        owner[i] = owner[i] == -1 ? x : -2;
      }
    }
  }
  int lowRest = q;
  long long privateTotal = 0;
  vector<unsigned short> freq(N);
  for (int i = 0; i < N; i++)
    if (owner[i] != -1) {
      lines[i] = 0;
      if (owner[i] >= 0) {
        freq[owner[i]]++;
        privateTotal++;
      }
    }
  for (int x : rest)
    lowRest = min(lowRest, int(freq[x]));
  radon(lines);
  int z = d.anchor, w = mul(6, inv[mul(z, z) ^ z ^ 246]), t = d.plane;
  vector<unsigned char> reducible(N);
  for (int r = 0; r < q; r++) {
    if (t == r) {
      fill_n(&reducible[t * q], q, 1);
      continue;
    }
    int slope = mul(r ^ z, r ^ w);
    if (t < q)
      slope = mul(slope, inv[t ^ r]);
    for (int a = 0; a < q; a++)
      reducible[a * q + mul(slope, a ^ r)] = 1;
  }
  for (int x : rest) {
    assert(!reducible[x] && lines[x] == 0);
    reducible[x] = 1;
  }
  int low = q, total = 0, cols = 0;
  for (int x = 0; x < N; x++)
    if (!reducible[x]) {
      low = min(low, lines[x]);
      total += lines[x];
      cols++;
    }
  return {expected, int(rest.size()), privateTotal, lowRest, cols, low, total};
}
int main(int argc, char **argv) {
  init();
  for (int s = 0; s < q; s++)
    for (int j = 1; j < q; j *= 2)
      if (mul(s, j) & 1)
        dual[s] |= j;
  assert(argc == 3);
  FILE *f = fopen(argv[1], "rb");
  assert(f);
  vector<unsigned> rest;
  unsigned p;
  while (fread(&p, 4, 1, f))
    rest.push_back(p);
  fclose(f);
  assert(rest.size() == 632837);
  for (int i = 0; i < atoi(argv[2]); i++) {
    vector<Data> input(q - 1);
    for (auto &d : input) {
      if (scanf("%d%d", &d.anchor, &d.plane) != 2 || d.anchor != i)
        return 1;
      for (auto &row : d.p)
        for (int &x : row)
          if (scanf("%d", &x) != 1 || x < 0 || x >= q)
            return 1;
    }
    int w = mul(6, inv[mul(i, i) ^ i ^ 246]), v = w ^ i, k = mul(w, i);
    Lists lists;
    for (unsigned p : rest) {
      int a = ((p >> 20) & 1023) ^ v;
      int b = ((p >> 10) & 1023) ^ k ^ mul(a, v), c = (p & 1023) ^ mul(a, k);
      int t = b ? mul(c, inv[b]) : q;
      assert(t != i && t != w && (b || c));
      lists[t].push_back(a * q + (b ? b : c));
    }
    vector<Stats> output(q - 1);
#pragma omp parallel for schedule(dynamic)
    for (int j = 0; j < q - 1; j++)
      output[j] = stats(input[j], lists[input[j].plane]);
    int lo = q, lr = q;
    for (int j = 0; j < q - 1; j++) {
      printf("%d %d", i, input[j].plane);
      for (auto n : output[j])
        printf(" %lld", n);
      printf("\n");
      lo = min(lo, int(output[j][5]));
      lr = min(lr, int(output[j][3]));
    }
    fflush(stdout);
    fprintf(stderr, "%d %d %d\n", i, lo, lr);
  }
}
