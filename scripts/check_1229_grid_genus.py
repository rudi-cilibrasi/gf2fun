"""Classify genera at most three in the degree-1229 square of side 24.

Build check_1229_grid_genus.cpp with OpenMP and supply the executable via --points.
"""
import argparse
from collections import Counter
from math import gcd
import os
from pathlib import Path
import subprocess

from flint import fmpz_mat, fmpz_poly

from check_1229_frobenius_curves import closed_places, elliptic_identity, smooth_torus_points
from check_1229_grid24 import CERT, RING, X, Y, first_relation, parse, read_supports, require
from check_1229_low_genus import candidate_places, smooth_rational_boundary
from check_1229_rational_cubics import verify as cubic
from check_1229_rational_21 import parameter
from check_factor_base import polynomial

CUBIC = (256, 461, 922)
QUINTIC = (234, 644, 878)
ELLIPTIC = (136, 683, 819)
PLANES = {
    (51, 512, 615): ([(0, 1), (1, 0), (2, 1), (0, 4), (4, 2)], 10, [4, 2, 4]),
    (102, 563, 819): ([(0, 2), (2, 0), (3, 1), (4, 1), (4, 3)], 11, [3, 1, 4]),
    (256, 307, 666): ([(0, 1), (1, 1), (2, 0), (1, 3), (4, 2)], 11, [5, 2, 2]),
}


def models():
    p = {}
    for m in range(1, 17):
        p[m] = closed_places(2**m+1, p, m)
    yield 0, p
    for trace in range(-2, 3):
        p = {}
        s, t = 2, trace
        for m in range(1, 17):
            p[m] = closed_places(2**m+1-t, p, m)
            s, t = t, trace*t-2*s
        yield 1, p
    for g in (2, 3):
        for p in candidate_places(g):
            yield g, p


def possible(rows, counts, options):
    a, b = max(rows).bit_length()-1, len(rows)-1
    boundary = smooth_rational_boundary(rows)
    torus = {}
    for m, n in enumerate(counts, 1):
        torus[m] = closed_places(n, torus, m)
    for g, p in options:
        if all(p[m] >= n+(boundary if m == 1 else 0) for m, n in torus.items()):
            missing = sum(m*(p[m]-n) for m, n in torus.items())
            if missing <= 2*(a*b+1-g):
                yield g, p


def counts_at(backend, jobs, rows, top):
    text = [str(top)]
    text += [" ".join(map(str, [len(r), *r])) for r in rows]
    out = subprocess.run([backend.resolve()], input="\n".join(text)+"\n", text=True,
                         capture_output=True, check=True,
                         env={**os.environ, "OMP_NUM_THREADS": str(jobs)})
    counts = [list(map(int, l.split())) for l in out.stdout.splitlines()]
    require(len(counts) == len(rows) and all(len(v) == top for v in counts), "count shape")
    return counts


def translate(points, a, b):
    result = set()
    for u, v in points:
        for i in (range(u+1) if a else [u]):
            for j in (range(v+1) if b else [v]):
                if i & u == i and j & v == j:
                    result ^= {(i, j)}
    return result


def drop(points):
    """Genus loss at the origin and rational points above it."""
    m = min(i+j for i, j in points)
    if m < 2:
        return 0
    chart = {(i+j-m, j) for i, j in points}
    vertical = {(i, i+j-m) for i, j in points}
    return m*(m-1)//2 + drop(chart) + drop(translate(chart, 0, 1)) + drop(vertical)


def distinct_powers(f):
    """Check all orders n at which a root of unity could be an eigenvalue ratio."""
    d = f.degree()
    require(f.factor()[1] == [(f, 1)], "reducible factor")
    x = fmpz_poly([0, 1])
    for n in range(1, 2*(d*(d-1))**2+1):
        if sum(gcd(k, n) == 1 for k in range(1, n+1)) > d*(d-1):
            continue
        cols = [(x**(n*j)) % f for j in range(d)]
        require(fmpz_mat([[a[i] for a in cols] for i in range(d)]).det() != 0,
                "coincident powers")


def plane(taps, rows, places):
    points, _, expected = PLANES[taps]
    d = max(i+j for i, j in points)
    h = RING.from_dict({p: 1 for p in points})
    # Coordinates V = r^256 and Z = r^205, giving r = Z^5/V^4.
    exponents = sorted(256*i+205*j for i, j in points)
    require([v-exponents[0] for v in exponents] == [0, *taps, 1229], "sparse support")
    a = max(rows).bit_length()-1
    require(a == max(j for _, j in points), "projection degree")
    content = polynomial(0)
    for j in range(a+1):
        content = content.gcd(polynomial(sum(1 << i for i, k in points if k == j)))
    require(content == 1, "vertical plane component")
    lifted = sum((X**(4*(a-i)+j)*Y**(5*i) for j, mask in enumerate(rows)
                  for i in range(a+1) if mask >> i & 1), RING.constant(0))
    require((lifted % h).is_zero(), "implicit identity")
    loss = sum(drop(translate(points, a, b)) for a in (0, 1) for b in (0, 1))
    infinity = [(j, d-i-j) for i, j in points]
    loss += drop(infinity) + drop(translate(infinity, 1, 0))
    loss += drop([(i, d-i-j) for i, j in points])
    require((d-1)*(d-2)//2-loss == 3, "genus upper bound")
    require([[p[1], p[2], p[3]] for g, p in places] == [expected], "Weil vector")
    n, m, l = expected
    t1, t2, t3 = 3-n, 5-n-2*m, 9-n-3*l
    e2 = (t1*t1-t2)//2
    e3 = (t3-t1*t2+e2*t1)//3
    f = fmpz_poly([8, -4*t1, 2*e2, -e3, e2, -t1, 1])
    order = int(f.resultant(fmpz_poly([0, 1])**1229-1))
    require(gcd(order, 2**1229-1) == 1, "common prime")
    if taps[0] == 51:
        q = fmpz_poly([4, 2, 0, 1, 1])
        require(f == fmpz_poly([2, 0, 1])*q, "elliptic factor")
        distinct_powers(q)
    elif taps[0] == 102:
        require(f == fmpz_poly([8, 0, 0, 2, 0, 0, 1]), "Newton slopes")
    else:
        distinct_powers(f)
    print(taps, "plane degree", d, "genus loss", loss, "Weil polynomial", f)


def rational(rows, k):
    w = polynomial(2)
    a, b = w**19*(w+1)**5, (w*w+w+1)**9
    c, d = (w*w+w+1)**(1 << (k-8)), w**(1 << (k-8))
    u, v = max(rows).bit_length()-1, len(rows)-1
    require(a.gcd(b) == c.gcd(d) == 1 and (a.degree(), c.degree()) == (v, u),
            "rational degrees")
    require(sum(a**i*b**(u-i)*c**j*d**(v-j) for j, mask in enumerate(rows)
                for i in range(u+1) if mask >> i & 1) == 0, "rational identity")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    supports = read_supports()
    options = list(models())
    require(len(options) == 176, "genus candidates")
    curves = {(supports[i], k): first_relation(supports[i], 1 << k)
              for i, k, _ in parse(CERT.read_text(), len(supports))}
    require(len(curves) == 1466, "curve count")
    active = dict(curves)
    for top, remaining in ((8, 447), (10, 153), (12, 55), (14, 27), (16, 18)):
        counts = counts_at(args.points, args.jobs, list(active.values()), top)
        pending = {}
        for key, v in zip(active, counts, strict=True):
            rows = curves[key]
            if top == 8 and key in ((CUBIC, 8), (ELLIPTIC, 11), (QUINTIC, 11)):
                require(all(smooth_torus_points(rows, m) == v[m-1] for m in (3, 6, 8)),
                        "independent point count")
            left = list(possible(rows, v, options))
            if left:
                pending[key] = left
        active = {key: curves[key] for key in pending}
        require(len(active) == remaining, "unexpected exclusion counts")
        print("Through degree", top, "remaining", len(active), flush=True)
    expected = {(CUBIC, k): 0 for k in range(8, 12)}
    expected[QUINTIC, 11] = 0
    expected.update({(ELLIPTIC, k): 1 for k in (10, 11)})
    for taps, (_, last, _) in PLANES.items():
        expected.update({(taps, k): 3 for k in range(8, last+1)})
        plane(taps, curves[taps, 8], pending[taps, 8])
        for k in range(9, last+1):
            prev = curves[taps, k-1]
            require(any(prev[1::2]), "inseparable Y projection")
            doubled = [sum(1 << (2*i) for i in range(c.bit_length()) if c >> i & 1)
                       for c in prev]
            require(doubled == curves[taps, k], "Frobenius change")
    require({key: min(g for g, _ in left) for key, left in pending.items()} == expected,
            "genus census")
    for k in (10, 11):
        elliptic_identity(curves[ELLIPTIC, k], 1 << k)
    cubic(256)
    for k in range(8, 12):
        rational(curves[CUBIC, k], k)
    parameter(curves[QUINTIC, 11])
    print("Low genera", Counter(expected.values()))


if __name__ == "__main__":
    main()
