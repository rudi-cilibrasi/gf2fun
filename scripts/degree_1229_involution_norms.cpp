// Reconstruct the binary norms for check_1229_seroussi_involution.py.
// Build with c++ -O3 -std=c++17 -march=native and link with NTL.
#include "known_offset_1229.hpp"
#include <stdexcept>

using namespace offset1229;

int main() {
    const GF2X f = read_mask();
    if (deg(f) != 1200 || !IterIrredTest(f))
        throw std::invalid_argument("expected the degree-1200 parent");
    const GF2XModulus field(f);
    for (int i = 0; i < 2; ++i) {
        GF2X p = MinPolyMod(read_mask(), field, 400);
        if (deg(p) != 400)
            throw std::logic_error("short linear orbit");
        std::cout << mask_hex(p) << '\n';
    }
    for (int i = 0; i < 513; ++i) {
        const GF2X a = read_mask(), b = read_mask();
        // For roots x,y of X^2+aX+b, propagate u_j=x^j+y^j in F_(2^400).
        // The absolute trace in the parent agrees since 1200/400 is odd.
        GF2X u, v = a;
        vec_GF2 trace;
        trace.SetLength(1600);
        for (long j = 0; j < 1600; ++j) {
            trace[j] = TraceMod(u, field);
            GF2X next = MulMod(a, v, field) + MulMod(b, u, field);
            u = v;
            v = next;
        }
        GF2X p = MinPolySeq(trace, 800);
        if (deg(p) != 800 || !IterIrredTest(p))
            throw std::logic_error("unexpected quadratic norm");
        std::cout << mask_hex(p) << '\n';
    }
}
