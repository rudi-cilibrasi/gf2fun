"""Find all height-19 rational parametrizations of (r,r^64) for degree-1229 pentanomials.

Pass --points with a build of check_1229_grid_genus.cpp.
"""
import argparse
from collections import Counter
from math import gcd
from pathlib import Path

from check_1229_grid_genus import counts_at, models, possible
from check_1229_grid24 import read_supports, require
from check_1229_q64_separated_models import MODELS
from check_degree_1229 import GROUP, check_known_order
from check_factor_base import irreducible, modulus, polynomial
from period_coordinate import mask_of

TAPS = (260, 583, 646)
# Only the first twenty positions of each block of 64 are allowed.
FORBIDDEN = sum(((1 << 44)-1) << (64*j+20) for j in range(20))


def relation(taps):
    f = sum(1 << i for i in (0, *taps, 1229))
    basis = {}
    first = None
    for i in range(7):
        v, full = (f << i) & FORBIDDEN, f << i
        while v:
            bit = v.bit_length()
            if bit not in basis:
                basis[bit] = v, full
                break
            a, b = basis[bit]
            v ^= a
            full ^= b
        else:
            if first is None:
                first = full
    if first is None:
        return None
    require(first & FORBIDDEN == 0, "invalid grid relation")
    rows = [(first >> (64*j)) & ((1 << 20)-1) for j in range(20)]
    require(rows[19] and 7-len(basis) == 21-max(rows).bit_length(), "wrong nullity")
    return rows


def kummer(rows):
    require(not any(rows[1:-1]), "not a nineteenth-power model")
    a, b = polynomial(rows[0]), polynomial(rows[-1])
    require(a.gcd(b) == 1, "common factor")
    branch = int((a.degree()-b.degree()) % 19 != 0)
    for p in (a, b):
        branch += sum(g.degree() for g, e in p.factor()[1] if e % 19)
    require(branch > 2, "rational Kummer curve")
    return 9*(branch-2)


def parameter(rows):
    require([(i, j) for j, c in enumerate(rows) for i in range(20) if c >> i & 1]
            == [(0, 0), (4, 4), (7, 9), (6, 10), (13, 19)], "implicit equation")
    f = modulus(1229, TAPS)
    check_known_order(f)
    t = polynomial(2)
    a, b = (t+1)**2, t**3+t+1
    x, u, y, v = a**5, t**4*b**5, t**4*b**3, a**3
    require(x.gcd(u) == y.gcd(v) == 1 and
            [z.degree() for z in (x, u, y, v)] == [10, 19, 13, 6], "degrees")
    result = sum(x**i*u**(13-i)*y**j*v**(19-j)
                 for j, c in enumerate(rows) for i in range(14) if c >> i & 1)
    require(result == 0, "implicit identity")
    m = a**323+t**260*b**323
    require(x**64*v+y*u**64 == m and m.degree() == 1229
            and mask_of(m).bit_count() == 75 and irreducible(m), "parameter polynomial")
    require(gcd(323*260*8, GROUP) == 1, "loss of order")
    w = t**323
    require(m.compose_mod(w, f) == 0 and (a.compose_mod(w, f)+t**260*b.compose_mod(w, f)) % f == 0,
            "parameter mismatch")
    require((x.compose_mod(w, f)+t**8*u.compose_mod(w, f)) % f == 0 and
            (y.compose_mod(w, f)+t**512*v.compose_mod(w, f)) % f == 0, "wrong root")
    check_known_order(m)


def examples(supports):
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-q64-parameter.txt"
    seen = set()
    for line in path.read_text().splitlines():
        h, z, l, m, n, u, v, p, q, a, b, c, e = map(int, line.split())
        taps = (l, m, n)
        require(taps in supports and gcd(z*u, GROUP) == 1, "invalid support or power")
        P, Q = polynomial(p), polynomial(q)
        require(P.gcd(Q) == 1 and p & q & 1, "uncancelled factor")
        terms = [offset+u*i for mask, offset in [(p, 0), (q, v)]
                 for i in range(mask.bit_length()) if mask >> i & 1]
        require(sorted(terms) == [0, *taps, 1229], "pentanomial expansion")
        require(a*u+b*v == z and c*u+e*v == 64*z, "power identity")

        def height(i, j):
            return max(max(i, 0)+max(j, 0)*P.degree()+max(-j, 0)*Q.degree(),
                       max(-i, 0)+max(-j, 0)*P.degree()+max(j, 0)*Q.degree())

        require(height(a, b) == 19 and height(c, e) == h <= 19, "bad height")
        seen.add((taps, z))
    require(len(seen) == 23 and len({t for t, z in seen}) == 21, "example count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    curves = {}
    supports = set(read_supports())
    examples(supports)
    for taps in sorted(supports):
        rows = relation(taps)
        if rows:
            curves[taps] = rows
    require(len(curves) == 19729, "incorrect number of nonempty kernels")
    rational = [next(models())]
    for h, expected in zip(range(4, 17, 2), (5617, 1764, 481, 112, 29, 10, 10), strict=True):
        counts = counts_at(args.points, args.jobs, list(curves.values()), h)
        curves = {key: rows for (key, rows), v in zip(curves.items(), counts, strict=True)
                  if list(possible(rows, v, rational))}
        require(len(curves) == expected, "unexpected point count exclusions")
        print("Through degree", h, "remaining", len(curves), flush=True)
    parameter(curves.pop(TAPS))
    require(set(curves) == {t for t, (left, *_rest) in MODELS.items() if left == 1 << 19},
            "wrong Kummer exceptions")
    print("Kummer genera", Counter(kummer(r) for r in curves.values()))
    print("Unique parameter model", TAPS, "with order preserved")


if __name__ == "__main__":
    main()
