#pragma once
#include <array>
#include <vector>

namespace signed_digits_1229 {
constexpr int n = 1229;
struct Digits { int a, b, sign_a, sign_b; };

inline std::vector<Digits> representatives(int weight = 3) {
    std::vector<Digits> rows{{0,0,0,0}};
    for (int a = 2; a <= n/2; ++a) {
        for (int sign : {1, -1}) rows.push_back({a, 0, sign, 0});
    }
    if (weight == 2) return rows;
    for (int u = 2; 3*u <= n; ++u) {
        for (int v = u; v <= n-2*u; ++v) {
            int w = n-u-v;
            std::array<int,3> gaps{u, v, w};
            if (gaps > std::array<int,3>{v, w, u} || gaps > std::array<int,3>{w, u, v}) continue;
            for (int s : {1, -1}) {
                for (int t : {1, -1}) rows.push_back({u, u+v, s, t});
            }
        }
    }
    return rows;
}
}
