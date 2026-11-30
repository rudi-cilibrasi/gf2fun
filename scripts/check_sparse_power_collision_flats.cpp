// Enumerate all specializations of formal norm patterns of odd weight at most five.
// Build with c++ -O3 -std=c++17 -o flats check_sparse_power_collision_flats.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Coordinate = std::int64_t;
using Point = std::array<Coordinate, 4>;
using Support = std::array<Coordinate, 5>;
using Chart = std::array<Point, 5>;

Point normal(Point a, const Point& b) {
    Coordinate divisor = 0;
    for (int j = 0; j < 4; ++j) {
        a[j] -= b[j];
        divisor = std::gcd(divisor, a[j]);
    }
    if (!divisor) throw std::runtime_error("identical terms");
    if (*std::find_if(a.begin(), a.end(), [](auto x) { return x != 0; }) < 0)
        divisor = -divisor;
    for (auto& x : a) x /= divisor;
    return a;
}

Chart restrict_to(const Chart& chart, const Point& equation, int dimension) {
    int pivot = 0;
    while (!equation[pivot]) ++pivot;
    Chart out{};
    Coordinate divisor = 0;
    for (int i = 0; i < 5; ++i) {
        int pos = 0;
        for (int j = 0; j < dimension; ++j) {
            if (j == pivot) continue;
            auto value = equation[pivot]*chart[i][j] - equation[j]*chart[i][pivot];
            out[i][pos++] = value;
            divisor = std::gcd(divisor, value);
        }
    }
    if (!divisor) throw std::runtime_error("empty restricted basis");
    for (auto& point : out)
        for (auto& x : point) x /= divisor;
    return out;
}

struct Census {
    int power;
    Support residues;
    std::vector<Point> pattern;
    std::set<Chart> visited[5];
    std::set<Support>& solutions;

    std::vector<Point> odd_terms(const Chart& chart, int dimension) const {
        std::vector<Point> all, odd;
        for (const auto& counts : pattern) {
            Point term{};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < dimension; ++j)
                    term[j] += counts[i]*chart[i+1][j];
            all.push_back(term);
        }
        std::sort(all.begin(), all.end());
        for (auto pos = all.begin(); pos != all.end();) {
            auto next = std::find_if(pos, all.end(), [&](auto term) { return term != *pos; });
            if ((next-pos)%2) odd.push_back(*pos);
            pos = next;
        }
        return odd;
    }

    bool matches_residues(const Support& s) const {
        for (int a = 1; a < power; ++a) {
            if (std::gcd(a, power) != 1) continue;
            bool same = true;
            for (int i = 0; i < 5; ++i)
                if ((a*s[i]-residues[i])%power) same = false;
            if (same) return true;
        }
        return false;
    }

    void finish_plane(const Chart& chart, const std::vector<Point>& terms) {
        std::map<Point, int> pairs;
        for (std::size_t i = 0; i < terms.size(); ++i)
            for (std::size_t j = 0; j < i; ++j)
                ++pairs[normal(terms[i], terms[j])];
        for (const auto& [direction, count] : pairs) {
            if (2*count < static_cast<int>(terms.size())-5) continue;
            const auto line = restrict_to(chart, direction, 2);
            Support s{};
            for (int i = 0; i < 5; ++i) s[i] = line[i][0];
            if (std::set<Coordinate>(s.begin(), s.end()).size() < 5 ||
                !matches_residues(s) || odd_terms(line, 1).size() > 5) continue;
            std::sort(s.begin(), s.end());
            const auto lower = s.front();
            for (auto& x : s) x -= lower;
            solutions.insert(s);
            Support reciprocal{};
            for (int i = 0; i < 5; ++i) reciprocal[i] = s.back()-s[4-i];
            solutions.insert(reciprocal);
        }
    }

    void visit(const Chart& chart, int dimension) {
        if (!visited[dimension].insert(chart).second ||
            std::set<Point>(chart.begin(), chart.end()).size() < 5) return;
        const auto terms = odd_terms(chart, dimension);
        if (terms.size() <= 5) {
            std::cout << "family " << dimension;
            for (auto v : residues) std::cout << ' ' << v;
            for (const auto& point : chart)
                for (int j = 0; j < dimension; ++j) std::cout << ' ' << point[j];
            std::cout << '\n';
            return;
        }
        if (dimension == 2) {
            finish_plane(chart, terms);
            return;
        }
        std::set<Point> equations;
        for (int i = 0; i < 6; ++i)
            for (int j = i+1; j < static_cast<int>(terms.size()); ++j)
                equations.insert(normal(terms[i], terms[j]));
        for (const auto& equation : equations) {
            if (dimension == 4) {
                const auto dot = std::inner_product(equation.begin(), equation.end(),
                                                    residues.begin()+1, Coordinate{0});
                if (dot%power) continue;
            }
            visit(restrict_to(chart, equation, dimension), dimension-1);
        }
    }
};

int main() {
    int power;
    if (!(std::cin >> power) || (power != 9 && power != 11 && power != 13)) return 1;
    std::set<Support> solutions;
    Support residues{};
    while (std::cin >> residues[0]) {
        for (int i = 1; i < 5; ++i) if (!(std::cin >> residues[i])) return 1;
        int count;
        if (residues[0] != 0 || !(std::cin >> count) || count < 1 || count > 256) return 1;
        Census search{power, residues, {}, {}, solutions};
        search.pattern.resize(count);
        for (auto& point : search.pattern)
            for (auto& x : point) if (!(std::cin >> x) || x < 0 || x > power) return 1;
        Chart basis{};
        for (int j = 0; j < 4; ++j) basis[j+1][j] = 1;
        search.visit(basis, 4);
    }
    if (!std::cin.eof()) return 1;
    for (const auto& s : solutions) {
        std::cout << "support";
        for (auto x : s) std::cout << ' ' << x;
        std::cout << '\n';
    }
}
