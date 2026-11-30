"""Verify six radical-field specializations of X_1(2,12) for the degree-1229 cofactor.

The default checks the algebra, the exact planted point order and the archived
native output. Pass --ecm /path/to/ecm to repeat the stage-two control and all
eighteen production runs serially with GMP-ECM 7.0.5.
"""
import argparse
import gzip
from math import gcd, prod
from pathlib import Path
import re

from flint import fmpz

from check_degree_1229 import COFACTOR, PRIMES
from check_1229_quadratic_elliptic_cardinalities import add, check, multiply
from check_1229_quadratic_torsion_ecm import division, modular_points, torsion_curve, unit
from check_1229_twelve_torsion_ecm import ROWS, curve, prior_suyama_invariants, transcript

N = 1229
DATA = Path(__file__).resolve().parents[1] / "data/degree-1229-sextic-modular-ecm.log.gz"
PRODUCTION = (1000000, 1045563762)
CONTROL = (10000, 2000000)
CONTROL_FACTORS = ((2, 5), (3, 1), (37, 1), (2459, 1), (7789, 1), (8719, 1), (1481189, 1))


def modular_seed(n, a):
    check(pow(a, 6, n) == 2 % n, "incorrect sixth root of two")
    u = (1-division(a**4, 2, n)) % n
    v = a*(1-division(a*a, 2, n)) % n
    check((v*v-u*(u*u-u+1)) % n == 0, "point misses X_1(2,12)")
    # Moving u to u-1/3 puts the modular curve into short Weierstrass form.
    return (u-division(1, 3, n)) % n, v


def specializations(n, count):
    seed = modular_seed(n, pow(2, pow(6, -1, N), n))
    point = None
    for _ in range(count):
        point = add(point, seed, division(2, 3, n), n)
        check(point is not None, "the modular parameter reached infinity")
        u, v = (point[0]+division(1, 3, n)) % n, point[1]
        check((v*v-u*(u*u-u+1)) % n == 0, "incorrect modular multiple")
        t = division(4*v, u*v*v-u-3*v*v-1, n)
        a, b = (t*t-2*v*t-2) % n, -(t*t-1)*(v*t+1)**2 % n
        j = division(256*(a*a-3*b)**3, b*b*(a*a-4*b), n)
        shift = division(a, 3, n)
        short = (b-a*shift) % n
        x = (t+1)*(v*t+1) % n
        y = t*x % n
        check((y*y-x*(x*x+a*x+b)) % n == 0, "incorrect order-twelve candidate")
        q = (x+shift) % n, y
        check(multiply(12, q, short, n) is None and multiply(4, q, short, n) is not None,
              "incorrect order of Q")
        six = multiply(6, q, short, n)
        check(six is not None and six[1] == 0, "incorrect order of 6Q")
        # (0,0) in the original coordinates is a different rational two-torsion point.
        unit(six[0]-shift, n)
        yield a, b, j


def twists(n, a, b, k):
    def cubic(x):
        return unit(x*(x*x+a*x+b), n)

    x0 = N+k
    d0 = cubic(x0)
    x1 = division(-a, 1+4*d0, n)
    rows = []
    for x in (x0, x1, 4*d0*x1 % n):
        d = cubic(x)
        quadratic, linear = d*a % n, d*d*b % n
        shift = division(quadratic, 3, n)
        short = (linear-quadratic*shift) % n
        constant = (2*shift**3-linear*shift) % n
        X, Y = (d*x+shift) % n, d*d % n
        check((Y*Y-X**3-short*X-constant) % n == 0, "point misses the twist")
        rows.append((short, X, Y, d))
    check((rows[2][3]-4*d0*rows[1][3]) % n == 0, "incorrect twist relation")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path)
    args = parser.parse_args()
    for p, a, order in ((41, 13, 8), (47, 16, 48)):
        seed = modular_seed(p, a)
        short = division(2, 3, p)
        check(multiply(order, seed, short, p) is None and
              all(multiply(order//q, seed, short, p) is not None
                  for q in (2, 3) if order % q == 0), "incorrect modular seed reduction")
    # Both good residue characteristics are prime to 48, so differing reductions prove infinite order.
    names = [f"probe-{k}-{i}" for k in range(1, 7) for i in range(3)] + ["control74"]
    parts = re.split(r"^=== ([\w-]+) ===\n", gzip.decompress(DATA.read_bytes()).decode(), flags=re.MULTILINE)
    check(parts[0] == "" and parts[1::2] == names, "wrong transcript index")
    logs = dict(zip(names, parts[2::2]))
    p = PRIMES[2]
    n = COFACTOR*p
    a, b, _ = list(specializations(n, 2))[1]
    probe = twists(n, a, b, 2)[0]
    short, x, y, d = (v % p for v in probe)
    check(pow(d, (p-1)//2, p) == 1, "planted point lies on the opposite twist")
    order = prod(q**e for q, e in CONTROL_FACTORS)
    check(order == 878598273398516257632 and all(fmpz(q).is_prime() for q, _ in CONTROL_FACTORS),
          "incorrect planted order factorization")
    check(multiply(order, (x, y), short, p) is None and
          all(multiply(order//q, (x, y), short, p) is not None for q, _ in CONTROL_FACTORS),
          "incorrect planted point order")
    check([q**e for q, e in CONTROL_FACTORS if q**e > CONTROL[0]] == [1481189] and
          1481189 < CONTROL[1], "incorrect stage-two residual")
    transcript(logs["control74"], n, probe, *CONTROL, p)
    if args.ecm:
        transcript(None, n, probe, *CONTROL, p, args.ecm)

    prior = list(prior_suyama_invariants())
    prior.extend(curve(row)[-1] for row in ROWS)
    prior.extend(torsion_curve(t, s, COFACTOR)[2] for t, s in modular_points(COFACTOR, 20))
    for k, (a, b, j) in enumerate(specializations(COFACTOR, 6), 1):
        differences = 1
        for u in prior:
            differences = differences * (j-u) % COFACTOR
        check(gcd(differences, COFACTOR) == 1, "old or repeated j at a divisor")
        prior.append(j)
        for i, row in enumerate(twists(COFACTOR, a, b, k)):
            transcript(logs[f"probe-{k}-{i}"], COFACTOR, row, *PRODUCTION, 0)
            if args.ecm:
                transcript(None, COFACTOR, row, *PRODUCTION, 0, args.ecm)
    print("Six distinct full 2-by-12 torsion specializations at every prime divisor.")
    print("Eighteen completed ECM runs, zero factors of C; the planted 74-bit stage-two control passed.")


if __name__ == "__main__":
    main()
