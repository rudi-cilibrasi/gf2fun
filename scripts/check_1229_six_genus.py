"""Shift six, genus through three. Build check_1229_all_shifts.cpp with
-DSHIFT_SIX_24 for --census and check_1229_grid_genus.cpp for --points.
"""
import argparse
from collections import Counter
from itertools import permutations
from math import gcd
from pathlib import Path

from check_1229_grid_genus import counts_at, drop, models, possible, translate
from check_1229_q64_parameter import TAPS, kummer, parameter
from check_1229_six_pencils import grid_census, read_supports, require
from check_degree_1229 import GROUP, check_known_order
from check_factor_base import irreducible, modulus, polynomial
from period_coordinate import mask_of

RATIONAL = {(126, 662, 1040): (5, 2**10+2**16+2**19, 173),
            (189, 630, 693): (1+8+1024+2048, 2**19, 355)}
PLANES = {
    (65, 130, 453): (2, (-1, 1, 7, -5), 4, [2, 2, 1]),
    (65, 453, 1034): (3, (5, -3, 1, -1), 4, [3, 2, 4]),
    (126, 709, 1099): (3, (-7, 5, 5, -3), 7, [4, 1, 3]),
    (130, 646, 971): (2, (5, -3, 1, -1), 6, [6, 0, 1]),
    (189, 646, 914): (1, (-7, 9, -1, -1), 5, [4, 2, 0]),
}
PRIMES = {(67, 134, 648): 11, (137, 274, 573): 29, (139, 773, 951): 61,
          (191, 465, 519): 29, (196, 339, 641): 37, (245, 382, 901): 29,
          (376, 587, 697): 23}


def rational(taps):
    p, q, weight = RATIONAL[taps]
    u, v, t = map(polynomial, (p, q, 2))
    f = modulus(1229, taps)
    require(u.compose(t**63)+t**32*v.compose(t**63) == f, "support")
    require(u.gcd(v) == 1 and max(u.degree(), v.degree()) == 19, "X")
    require(max(u.degree()+32, v.degree())-(t**32).gcd(v).degree() == 24, "Y")
    m = u**63+t**32*v**63
    require(m.degree() == 1229 and mask_of(m).bit_count() == weight, "weight")
    require(irreducible(f) and irreducible(m) and gcd(63*32, GROUP) == 1, "order")
    require(m.compose_mod(t**63, f) == 0, "parameter")
    for h in f, m:
        check_known_order(h)


def support(rows):
    return [(i, j) for j, row in enumerate(rows) for i in range(25) if row >> i & 1]


def symmetry(points, p):
    require(p >= 11 and all(p % d for d in range(2, p)), "odd prime")
    for (x, y), (u, v) in permutations(points, 2):
        if gcd(u-x, v-y) not in (1, 3, 5):
            continue
        cross = [(u-x)*(b-y)-(v-y)*(a-x) for a, b in points]
        if min(cross) == 0 and cross.count(0) == 2 and all(c % p == 0 for c in cross):
            return
    raise ArithmeticError("no odd edge with symmetry")


def plane(taps, rows, args, options):
    genus, (a, b, c, e), d, places = PLANES[taps]
    det = abs(a*e-b*c)
    require(det in (2, 4, 16), "lattice")
    def column(r, s):
        values = [r*x+s*y for x, y in support(rows)]
        m = min(values)
        require(all((w-m) % det == 0 for w in values), "exponents")
        return [(w-m)//det for w in values]
    points = list(zip(column(a, b), column(c, e)))
    require(max(i+j for i, j in points) == d, "plane degree")
    loss = sum(drop(translate(points, i, j)) for i in (0, 1) for j in (0, 1))
    infinity = [(j, d-i-j) for i, j in points]
    loss += drop(infinity) + drop(translate(infinity, 1, 0))
    loss += drop([(i, d-i-j) for i, j in points])
    require((d-1)*(d-2)//2-loss == genus, "upper bound")
    small = [sum(1 << i for i, j in points if j == k) for k in range(max(y for x, y in points)+1)]
    counts, = counts_at(args.points, args.jobs, [small], 16)
    require([(g, [p[i] for i in (1, 2, 3)]) for g, p in possible(small, counts, options)]
            == [(genus, places)], "closed places")
    print(taps, genus, d, loss, places)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", required=True)
    parser.add_argument("--points", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for t in RATIONAL:
        rational(t)
    taps = read_supports()
    curves = {taps[i]: rows for i, rows in grid_census(taps, args.census).items()}
    options = list(models())
    for h, expected in zip(range(4, 17, 2), (41908, 29821, 8279, 2014, 352, 52, 30), strict=True):
        counts = counts_at(args.points, args.jobs, list(curves.values()), h)
        survivors = {}
        for (t, r), v in zip(curves.items(), counts, strict=True):
            candidates = possible(r, v, options)
            choices = list(candidates) if h == 16 else next(candidates, None)
            if choices:
                survivors[t] = r
                if h == 16 and t in PRIMES:
                    require(all(g > 0 for g, _ in choices), "rational curve")
        curves = survivors
        require(len(curves) == expected, h)
        print(h, expected, flush=True)
    parameter(curves.pop(TAPS))
    for t in RATIONAL:
        require(max(curves.pop(t)).bit_length() == 25, "height")
    for t, p in PRIMES.items():
        symmetry(support(curves.pop(t)), p)
    for t in PLANES:
        plane(t, curves.pop(t), args, options)
    genera = Counter(kummer(r) for r in curves.values())
    require(sum(genera.values()) == 15 and min(genera) == 63, "Kummer")
    print(genera)


if __name__ == "__main__":
    main()
