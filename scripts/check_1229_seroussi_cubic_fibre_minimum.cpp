// Exact signed support optimization for the cubic pullback relations.
// Build with c++ -O3 -std=c++17 FILE -lgmpxx -lgmp -o cubic-minimum.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = uint32_t;
using V = std::vector<U>;
using L = int64_t;
uint16_t mul[1024][1024], sq[1024], inv[1024];
// Arithmetic in the common basis with modulus X^10+X^3+1.
void tables() {
  for (U a = 0; a < 1024; a++) {
    U v = a;
    for (U j = 1; j < 1024; j *= 2) {
      for (U i = 0; i < j; i++)
        mul[a][j + i] = mul[a][i] ^ v;
      v *= 2;
      if (v & 1024)
        v ^= 0x409;
    }
    sq[a] = mul[a][a];
    for (U b = 1; b < 1024; b++)
      if (mul[a][b] == 1)
        inv[a] = b;
  }
}
// The three coefficients of the minimal polynomial of 6/(t^2+t+246).
U image(U z) {
  U a = z >> 20, b = (z >> 10) & 1023, c = z & 1023;
  U l = 1 ^ 246 ^ a ^ b, k = mul[246][1 ^ a] ^ c;
  U sc = inv[mul[246][sq[l]] ^ mul[l][k] ^ sq[k]];
  if (!sc)
    throw std::runtime_error("pole");
  U mid = sq[b] ^ b ^ mul[a][b] ^ c ^ sq[246], lo = sq[a] ^ a ^ 246;
  return U(mul[mul[6][sc]][mid]) << 20 | U(mul[mul[sq[6]][sc]][lo]) << 10 |
         mul[mul[6][sq[6]]][sc];
}
void build_graph(const std::string &source, const std::string &work) {
  tables();
  U *index = static_cast<U *>(calloc(1ul << 30, 4));
  if (!index)
    throw std::bad_alloc();
  V masks, parent;
  masks.reserve(110000000);
  parent.reserve(110000000);
  std::ifstream in(source, std::ios::binary);
  if (!in)
    throw std::runtime_error(source);
  U m;
  while (in.read((char *)&m, 4)) {
    if (m >= (1u << 30) || index[m])
      throw std::runtime_error("duplicate or invalid cubic");
    index[m] = masks.size() + 1;
    masks.push_back(m);
  }
  for (U j = 0; j < masks.size(); j++) {
    auto z = image(masks[j]);
    auto id = index[z];
    if (id == 0) {
      index[z] = id = masks.size() + 1;
      masks.push_back(z);
    }
    parent.push_back(id - 1);
  }
  free(index);
  std::cerr << "done " << masks.size() << "\n";
  for (auto p : {std::pair{"masks", &masks}, std::pair{"parent", &parent}}) {
    std::ofstream out(work + "/" + p.first + ".bin", std::ios::binary);
    out.write((char *)p.second->data(), p.second->size() * 4);
    if (!out)
      throw std::runtime_error("graph output failed");
  }
}

constexpr U none = UINT32_MAX;
// The input and output streams consist of little-endian fixed-width integers.
template <class T> std::vector<T> read(const std::string &p) {
  std::ifstream f(p, std::ios::ate | std::ios::binary);
  if (!f)
    throw std::runtime_error(p);
  size_t n = f.tellg();
  std::vector<T> words(n / sizeof(T));
  if (n % sizeof(T))
    throw std::runtime_error("truncated graph data");
  f.seekg(0);
  if (!f.read((char *)words.data(), n))
    throw std::runtime_error("graph read failed");
  return words;
}
struct ResidueHash {
  size_t operator()(mpz_class const &v) const {
    return mpz_fdiv_ui(v.get_mpz_t(), 18446744073709551557ul);
  }
};
struct SetHash {
  size_t operator()(V const &v) const {
    uint64_t h = 0;
    for (auto x : v)
      h = (h + x + 1) * 0x9e3779b97f4a7c15ul;
    return h ^ (h >> 32);
  }
};
const mpz_class group_order = (mpz_class(1) << 1229) - 1;
mpz_class G = group_order;
// Intern full 1,229-bit residues and finite preferred-state sets; none means
// the full group.
struct States {
  std::vector<mpz_class> words;
  std::unordered_map<mpz_class, U, ResidueHash> word_index;
  std::vector<V> sets;
  std::unordered_map<V, U, SetHash> set_index;
  std::map<std::pair<U, L>, U> transformed;
  std::unordered_map<uint64_t, std::pair<U, bool>> combos;
  States() {
    intern(0);
    set(V{0});
  }
  U intern(const mpz_class &x) {
    auto [i, inserted] = word_index.emplace(x, words.size());
    if (inserted)
      words.push_back(x);
    return i->second;
  }
  U set(const V &x) {
    auto [i, inserted] = set_index.emplace(x, sets.size());
    if (inserted)
      sets.push_back(x);
    return i->second;
  }
  // Division by 1024 modulo 2^1229-1 rotates the low ten bits to the high end.
  U translate(U set_id, L e) {
    if (set_id == 0 && !e)
      return 0;
    auto key = std::pair{set_id, e};
    auto it = transformed.find(key);
    if (it != transformed.end())
      return it->second;
    V o;
    for (U a : sets[set_id]) {
      mpz_class t = words[a] - e;
      if (t < 0)
        t += G;
      if (t >= G)
        t -= G;
      mpz_class r;
      if (G == group_order)
        r = (t >> 10) + ((t % 1024) << 1219);
      else
        r = t * 21064 % G;
      o.push_back(intern(r));
    }
    std::sort(o.begin(), o.end());
    auto id = set(o);
    transformed.emplace(key, id);
    return id;
  }
  std::pair<U, bool> combine(U a, U b) {
    if (a == b)
      return {a, false};
    if (b < a)
      std::swap(a, b);
    uint64_t k = (uint64_t(a) << 32) | b;
    auto it = combos.find(k);
    if (it != combos.end())
      return it->second;
    const V &x = sets[a];
    const V &y = sets[b];
    V o;
    std::set_intersection(x.begin(), x.end(), y.begin(), y.end(),
                          std::back_inserter(o));
    bool gap = o.empty();
    if (gap)
      std::set_union(x.begin(), x.end(), y.begin(), y.end(),
                     std::back_inserter(o));
    std::pair<U, bool> val{set(o), gap};
    combos[k] = val;
    return val;
  }
  bool has(U set_id, U word) const {
    if (set_id == none)
      return true;
    auto const &s = sets[set_id];
    return std::binary_search(s.begin(), s.end(), word);
  }
  U step(U parent, L e) {
    mpz_class t = (words[parent] << 10) + e;
    t %= G;
    if (t < 0)
      t += G;
    return intern(t);
  }
};
int solve_graph(const std::string &w, bool calibrated) {
  auto st = std::chrono::steady_clock::now();
  auto elapsed = [&]() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - st)
        .count();
  };
  auto masks = read<U>(w + "/masks.bin"), parent = read<U>(w + "/parent.bin");
  auto weights = read<L>(w + "/weights.bin");
  if (G != group_order) {
    for (auto &e : weights) {
      e %= 36871;
      if (e < 0)
        e += 36871;
      if (!e)
        throw std::runtime_error("vanished initial coefficient");
    }
  }
  size_t n = masks.size();
  std::vector<unsigned char> fixed(n);
  if (calibrated) {
    auto known = read<U>(w + "/known-id.bin");
    for (auto v : known)
      fixed.at(v) = 1;
  }
  auto weight = [&](U v) -> L { return v < weights.size() ? weights[v] : 0; };
  if (n != parent.size() || weights.size() > n)
    throw std::runtime_error("invalid graph lengths");
  // Reverse adjacency in the closure contains at most two children per vertex.
  std::vector<U> left(n, none), right(n, none), message(n), gain(n);
  std::vector<uint8_t> remaining(n);
  for (U i = 0; i < n; i++) {
    auto p = parent[i];
    if (left[p] == none)
      left[p] = i;
    else if (right[p] == none)
      right[p] = i;
    else
      return 2;
  }
  V queue;
  queue.reserve(n);
  for (U i = 0; i < n; i++) {
    remaining[i] = (left[i] != none) + (right[i] != none);
    if (!remaining[i])
      queue.push_back(i);
  }
  States states;
  uint64_t lower = 0;
  // Preferred parent values realize the optimum. Any other parent value costs
  // one extra.
  auto observe = [&](U v, U l, U r) {
    auto lset = l == none ? 0 : message[l], rset = r == none ? 0 : message[r];
    auto [s, gap] = lset == none   ? std::pair{rset, false}
                    : rset == none ? std::pair{lset, false}
                                   : states.combine(lset, rset);
    lower += gap;
    gain[v] = (l == none ? 0 : gain[l]) + (r == none ? 0 : gain[r]) +
              (weight(v) != 0) - gap;
    message[v] =
        (fixed[v] || s == none) ? none : states.translate(s, weight(v));
  };
  for (size_t k = 0; k < queue.size(); k++) {
    U v = queue[k];
    observe(v, left[v], right[v]);
    if (!--remaining[parent[v]])
      queue.push_back(parent[v]);
    if (k % 10000000 == 0)
      std::cerr << "tree " << k << " queue " << queue.size() << " symbols "
                << states.words.size() << " types " << states.sets.size()
                << " time " << elapsed() << "\n";
  }
  std::cerr << "acyclic " << queue.size() << " of " << n << " symbols "
            << states.words.size() << " types " << states.sets.size() << "\n";
  std::ofstream moves(w + "/global-pivots.tsv"), shape(w + "/cycle.tsv"),
      knownterms(w + "/calibrated.tsv");
  mpz_class sum = 0;
  uint64_t used = 0, changed = 0, added = 0, removed = 0;
  struct Job {
    U v, p;
    bool cycle;
  };
  std::vector<Job> stack;
  auto record = [&](U v, U x, U parent) {
    mpz_class newz =
        (weight(v) + 1024 * states.words[parent] - states.words[x]) % G;
    if (newz < 0)
      newz += G;
    if (fixed[v] && newz != 0)
      knownterms << (masks[v] + (1ul << 30)) << ' ' << newz << '\n';
    if (!fixed[v] &&
        newz != (weight(v) >= 0 ? mpz_class(weight(v)) : G + weight(v))) {
      ++changed;
      added += (weight(v) == 0 && newz != 0);
      removed += (weight(v) != 0 && newz == 0);
    }
    if (x) {
      ++used;
      sum += states.words[x];
      moves << (masks[v] + (1ul << 30)) << ' ' << states.words[x] << '\n';
    }
  };
  auto other = [&](U v) -> U {
    auto a = left[v], b = right[v];
    return a != none && remaining[a] ? b : a;
  };
  auto off_cycle_set = [&](U v) -> U {
    auto c = other(v);
    return c == none ? 0 : message[c];
  };
  // On each cycle find two adjacent vertices for which setting both states to
  // zero is optimal.
  V starts;
  for (U i = 0; i < n; i++)
    if (remaining[i] == 1) {
      V cycle;
      for (U v = i; remaining[v] == 1; v = parent[v]) {
        remaining[v] = 2;
        cycle.push_back(v);
      }
      U anchor = none;
      for (auto v : cycle)
        if (weight(v) == 0 && off_cycle_set(v) == 0 &&
            off_cycle_set(parent[v]) == 0) {
          anchor = v;
          break;
        }
      shape << cycle.size() << ' ' << anchor << '\n';
      if (anchor == none) {
        std::cerr << "UNANCHORED " << cycle.size() << " mask " << masks[i]
                  << "\n";
        return 3;
      }
      message[anchor] =
          fixed[anchor] ? none : states.translate(0, weight(anchor));
      gain[anchor] = 0;
      if (parent[anchor] == anchor) {
        std::cerr << "unexpected self cycle\n";
        return 4;
      }
      U chain = anchor;
      while (parent[chain] != anchor) {
        U v = parent[chain];
        observe(v, chain, other(v));
        chain = v;
      }
      auto off = other(anchor);
      lower += !states.has(message[chain], 0);
      if (off != none)
        lower += !states.has(message[off], 0);
      starts.push_back(anchor);
      for (auto v : cycle)
        remaining[v] = 3;
    }
  // Recover attaining row coefficients, counting omitted children too.
  for (auto anchor : starts) {
    auto v = anchor;
    if (auto c = other(v); c != none)
      stack.push_back({c, 0, false});
    auto ca = left[v];
    if (ca == none || !remaining[ca])
      ca = right[v];
    stack.push_back({ca, 0, true});
    while (!stack.empty()) {
      auto [v, p, iscycle] = stack.back();
      stack.pop_back();
      if (iscycle && v == anchor) {
        record(v, 0, p);
        continue;
      }
      if (!iscycle && p == 0 && gain[v] == unsigned(!states.has(message[v], 0)))
        continue;
      U x = 0;
      if (left[v] != none) {
        auto ls = left[v] == none ? 0 : message[left[v]],
             rs = right[v] == none ? 0 : message[right[v]];
        auto [preferred, unused] = ls == none   ? std::pair{rs, false}
                                   : rs == none ? std::pair{ls, false}
                                                : states.combine(ls, rs);
        if (!fixed[v] && states.has(message[v], p))
          x = states.step(p, weight(v));
        else if (!states.has(preferred, 0))
          x = states.sets[preferred][0];
      }
      record(v, x, p);
      for (U a : {left[v], right[v]}) {
        if (a != none)
          stack.push_back({a, x, bool(remaining[a])});
        else if (x)
          ++added;
      }
    }
  }
  if (weights.size() - removed + added != lower) {
    std::cerr << "wrong reconstruction " << weights.size() - removed + added
              << " vs " << lower << "\n";
    return 5;
  }
  // If this product is a unit, all comparisons of preferred states survive
  // reduction modulo every nontrivial divisor of the group order.
  mpz_class discriminant = 1, common;
  for (size_t i = 0; i < states.words.size(); ++i) {
    for (size_t j = 0; j < i; ++j)
      discriminant = discriminant * (states.words[i] - states.words[j]) % G;
  }
  mpz_gcd(common.get_mpz_t(), discriminant.get_mpz_t(), G.get_mpz_t());
  std::ofstream labels(w + "/states.txt");
  for (const auto &word : states.words)
    labels << word << '\n';
  std::cout << "points " << n << " cycles " << starts.size() << " initial "
            << weights.size() << " minimum " << lower << " gain "
            << weights.size() - lower << " pivots " << used
            << " changed-reached " << changed << " added " << added
            << " removed " << removed << " exponent " << sum % G << " states "
            << states.words.size() << " sets " << states.sets.size()
            << " discriminant-gcd " << common << " runtime " << elapsed()
            << "\n";
  return 0;
}
int main(int argc, char **argv) {
  if (argc == 4 && std::string(argv[1]) == "--graph") {
    build_graph(argv[2], argv[3]);
    return 0;
  }
  if (argc >= 3 && std::string(argv[1]) == "--solve") {
    bool calibrated = false;
    for (int i = 3; i < argc; ++i) {
      const std::string flag(argv[i]);
      if (flag == "--calibrated")
        calibrated = true;
      else if (flag == "--small-prime")
        G = 36871;
      else
        throw std::runtime_error("unknown solve flag");
    }
    return solve_graph(argv[2], calibrated);
  }
  std::cerr << "Usage: --graph INITIAL_U32 DIRECTORY or --solve DIRECTORY "
               "[--calibrated] [--small-prime]\n";
  return 1;
}
