#include "cubic_secants_1229.hpp"
int main() {
  init();
  vector<Data> input;
  Data d;
  while (scanf("%d%d", &d.anchor, &d.plane) == 2) {
    for (auto &p : d.p)
      for (int &x : p)
        if (scanf("%d", &x) != 1 || x < 0 || x >= q)
          return 1;
    input.push_back(d);
  }
  vector<int> out(input.size());
#pragma omp parallel for schedule(dynamic, 2)
  for (int i = 0; i < (int)input.size(); ++i)
    out[i] = count_lines(input[i], i % 157 == 0);
  for (int i = 0; i < (int)out.size(); ++i)
    printf("%d %d %d\n", input[i].anchor, input[i].plane, out[i]);
}
