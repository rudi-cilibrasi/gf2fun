// Reverse reachability for the four binary coefficient sections.
// g++ -O3 -std=c++17 -fopenmp scripts/check_two_row_sections.cpp -o /tmp/sections
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Poly = uint64_t;

int degree(Poly x) { return 63 - __builtin_clzll(x); }

Poly polynomial_gcd(Poly x, Poly y) {
    while (x && y) {
        if (x < y) std::swap(x,y);
        x ^= y << (degree(x)-degree(y));
    }
    return x | y;
}

// Compress the even bits of a polynomial of degree below 64.
unsigned section(Poly x) {
    x &= 0x5555555555555555ULL;
    x = (x | (x >> 1)) & 0x3333333333333333ULL;
    x = (x | (x >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    x = (x | (x >> 4)) & 0x00ff00ff00ff00ffULL;
    x = (x | (x >> 8)) & 0x0000ffff0000ffffULL;
    return x | (x >> 16);
}

// Return the largest shortest path to zero, or -1 for incomplete reachability.
int radius(int a, int b, int c) {
    int size = 1 << std::max(b,c);
    std::vector<int> head(size,-1), next(4*size);
    for (Poly p = 0; p < Poly(size); ++p) {
        Poly pa = p ^ (p << a) ^ (p << b);
        Poly pb = p ^ (p << c);
        int edge = 4*p;
        for (unsigned q : {section(pa), section(pa>>1), section(pb), section(pb>>1)}) {
            next[edge] = head[q];
            head[q] = edge++;
        }
    }
    std::vector<int> queue(size), dist(size,-1);
    int tail = 1;
    dist[0] = 0;
    for (int i = 0; i < tail; ++i) {
        int q = queue[i];
        for (int e = head[q]; e >= 0; e = next[e]) {
            int p = e / 4;
            if (dist[p] < 0) {
                dist[p] = dist[q] + 1;
                queue[tail++] = p;
            }
        }
    }
    return tail == size ? dist[queue.back()] : -1;
}

int main() {
    for (int d = 2; d <= 20; ++d) {
        int total = 0, exceptions = 0, longest = 0;
#pragma omp parallel for schedule(dynamic) reduction(+:total,exceptions) reduction(max:longest)
        for (int i = 0; i < d*d; ++i) {
            int a = 1 + i%d, b = 1 + i/d;
            if (a >= b) continue;
            for (int c = b == d ? 1 : d; c <= d; ++c) {
                if (std::gcd(std::gcd(a,b),c) > 1) continue;
                if (polynomial_gcd(1+(1ULL<<a)+(1ULL<<b), 1+(1ULL<<c)) > 1) continue;
                ++total;
                int r = radius(a,b,c);
                if ((r < 0) != (b == c && b%2 == 1)) {
                    std::cerr << "Unexpected result " << a << ' ' << b << ' ' << c << ' ' << r << '\n';
                    std::abort();
                }
                exceptions += r < 0;
                longest = std::max(longest, r);
            }
        }
        std::cout << d << ' ' << total << ' ' << exceptions << ' ' << longest << std::endl;
    }
}
