"""Replay a four-triple rational 12-torsion ECM search on the degree-1229 cofactor.

The default verifies all rational starting points, good reductions and the archived
GMP-ECM transcripts. Specify --ecm /path/to/ecm to repeat both planted controls
and the 16 production runs serially using GMP-ECM 7.0.5.
"""
import argparse
from fractions import Fraction
import gzip
from math import gcd, isqrt, prod
import os
from pathlib import Path
import re
import subprocess

from flint import fmpz

from check_degree_1229 import COFACTOR, PRIMES
from check_1229_quadratic_elliptic_cardinalities import add, check, multiply
from check_1229_quadratic_torsion_ecm import modular_points, torsion_curve

TRANSCRIPTS = Path(__file__).resolve().parents[1] / "data/degree-1229-twelve-torsion-ecm.log.gz"
# t, x, y in the long Weierstrass model, signed discriminant squareclass
ROWS = (
    ("-2", "-65/72", "1625/1296", -143),
    ("1/2", "-357/32", "-17493/512", 17),
    ("-4", "-1131/2500", "573417/250000", -319),
    ("4", "-325/36", "-8125/324", 481),
    ("5/2", "-175/54", "-30625/7776", 73),
    ("5/3", "-1600/27", "-100000/243", 55),
    ("6", "-49/4", "-245/16", 2001),
    ("7/5", "-16524/125", "-353736/625", 299),
    ("-3/2", "-583/625", "148877/125000", -1599),
    ("-27/4", "-13225/2809", "-27984100/4615187", 1353),
    ("5/7", "531960/2401", "1052714520/117649", 11),
    ("-5/33", "47760680830171931860/213615685883841493857",
     "17477595183343638098401877775880/37863239745489849461067870786917", -29),
    ("9/7", "-287680/343", "-38132480/2401", 39),
    ("3/4", "1155", "75600", 2145),
    ("-6", "-2279/4802", "4213871/941192", -159),
    ("-21/4", "-85237178029856780903/298736958410795606528",
     "7526076165011683625612580081809/1825527749127214333560689881088", -76479),
)
TRIPLES = ((0, 8, 9), (2, 10, 11), (5, 12, 13), (3, 14, 15))
# row, B1, B2, factorization of the starting point's order at the planted prime
CONTROLS = {
    "planted74": (5, 50000, 10000000, ((2, 2), (3, 2), (7, 1), (947, 1),
                                        (33199, 1), (42179, 1), (3505559, 1))),
    "split74": (2, 150000, 300000000, ((2, 1), (3, 1), (347, 1), (1973, 1),
                                        (121447, 1), (264172133, 1))),
}


def residue(f, n):
    return f.numerator * pow(f.denominator, -1, n) % n


def is_square(q):
    return q > 0 and all(isqrt(v)**2 == v for v in (q.numerator, q.denominator))


def certify_infinite_order(a, b, x, y):
    """Good reductions of a torsion point have the same order away from the two residue primes."""
    orders = []
    for p in (101, 103, 107, 109, 113, 127, 131, 137):
        if any(n.denominator % p == 0 for n in (a, b, x, y)) or residue(4*a**3+27*b**2, p) == 0:
            continue
        ap = residue(a, p)
        point = residue(x, p), residue(y, p)
        multiple = None
        for order in range(1, p+2+isqrt(4*p)):
            multiple = add(multiple, point, ap, p)
            if multiple is None:
                break
        else:
            raise ArithmeticError("point order exceeds Hasse bound")
        for q, earlier in orders:
            if earlier != order and gcd(p*q, order*earlier) == 1:
                return
        orders.append((p, order))
    raise ArithmeticError("the two good reductions did not prove infinite order")


def curve(row):
    st, sx, sy, disc_class = row
    t, x, y = map(Fraction, (st, sx, sy))
    a1 = -(t**4-6*t*t+24*t-3)/(4*(t-1)**2)
    a3 = -(t+1)**2*(t*t-2*t+5)/(4*(t-1)**2)
    quadratic, linear, constant = a1*a1/4, a1*a3/2, a3*a3/4
    a = linear-quadratic**2/3
    b = constant-quadratic*linear/3+2*quadratic**3/27
    delta = -16*(4*a**3+27*b**2)
    check(delta == a3**3*(a1**3-27*a3), "incorrect discriminant")
    check(is_square(delta/disc_class), "incorrect discriminant squareclass")
    check(gcd(residue(delta, COFACTOR), COFACTOR) == 1, "bad reduction")
    j = residue(-110592*a**3/delta, COFACTOR)

    def translate(u, v):
        check(v*v+a1*u*v+a3*v == u**3, "invalid rational point")
        X, Y = u+quadratic/3, v+(a1*u+a3)/2
        check(Y*Y == X**3+a*X+b, "invalid short coordinates")
        return X, Y

    x, y = translate(x, y)
    certify_infinite_order(a, b, x, y)
    tx = -(t+1)*(t*t-2*t+5)/8
    torsion = tuple(residue(v, COFACTOR) for v in translate(tx, tx*(t*t-1)/4))
    ap = residue(a, COFACTOR)
    check(multiply(12, torsion, ap, COFACTOR) is None, "incorrect rational 12-torsion")
    for k in (4, 6):
        check(multiply(k, torsion, ap, COFACTOR) is not None, "order drop for the torsion point")
    return a, x, y, j


def prior_suyama_invariants():
    """The 1,576 distinct parameter-zero Suyama starts in the archived local C runs."""
    ranges = ((12290001, 64), (12291101, 336), (12293001, 384), (12294401, 24),
              (48617001, 320), (48618001, 192), (48622001, 192), (48623001, 24),
              (48624001, 12), (48625001, 8), (48626001, 8))
    sigmas = {s for first, count in ranges for s in range(first, first+count)}
    sigmas.update((337822396, 603373323, 666691412, 830745796, 855646623, 1636474920,
                   1728292507, 2114729147, 2143197677, 2500157470, 3040528710, 4246292294))
    check(len(sigmas) == 1576, "incorrect Suyama census")
    for sigma in sigmas:
        u, v = sigma*sigma-5, 4*sigma
        a = ((v-u)**3*(3*u+v)*pow(4*u**3*v, -1, COFACTOR)-2) % COFACTOR
        yield 256*(a*a-3)**3*pow(a*a-4, -1, COFACTOR) % COFACTOR


def jacobi_certificate(classes):
    """Verify sharpness over formal Legendre assignments compatible with C's Jacobi signs."""
    extras = [c for i, c in enumerate(classes) if all(i not in tr for tr in TRIPLES)]
    check(extras == [17, 73, 2001, 299], "wrong four extra classes")
    check([int(fmpz(c).jacobi(COFACTOR)) for c in extras] == [1, -1, -1, -1],
          "unexpected Jacobi signs")
    basis = (-1, 3, 5, 11, 13, 17, 23, 29, 37, 41, 53, 73)
    masks = []
    for c in classes:
        mask = sum(1 << i for i, b in enumerate(basis) if (c < 0 if b == -1 else c % b == 0))
        check(prod(b for i, b in enumerate(basis) if (mask >> i) & 1) == c,
              "incorrect squareclass encoding")
        masks.append(mask)
    target = sum(1 << i for i, b in enumerate(basis) if fmpz(b).jacobi(COFACTOR) == -1)
    counts = [sum((u & mask).bit_count() % 2 == 0 for mask in masks)
              for u in range(1 << len(basis))]
    check(min(counts) == 4 and counts.count(4) == 81, "incorrect minimum coverage")
    check(target == 3095 and counts[target] == 5, "incorrect odd-length sharpness control")
    check(234 ^ 3325 == target and (counts[234], counts[3325]) == (5, 6),
          "incorrect even-length sharpness control")
    check(counts[2103] == 4, "incorrect neutral pair for extension by two")


def transcript(log, n, row, b1, b2, factor, executable=None):
    a, x, y = (residue(v, n) for v in row[:3])
    if executable:
        command = [str(executable), "-param", "5", "-A", str(a), "-x0", str(x),
                   "-y0", str(y), str(b1), str(b2)]
        result = subprocess.run(command, input=f"{n}\n", text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, env={**os.environ, "OMP_NUM_THREADS": "1"})
        check((result.returncode == 0) == (factor == 0), result.stdout)
        log = result.stdout
    check("GMP-ECM 7.0.5 " in log and f"Input number is {n} " in log, log)
    check(f"Using B1={b1}, B2={b2}," in log and f"Weierstrass(A={a},y={y})" in log, log)
    for stage in (1, 2):
        check(re.search(rf"^Step {stage} took \d+ms$", log, re.MULTILINE), log)
    hits = re.findall(r"Factor found in step (\d+): (\d+)", log)
    check(hits == ([("2", str(factor))] if factor else []), log)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ecm", type=Path)
    args = ap.parse_args()
    curves = [curve(row) for row in ROWS]
    prior = [torsion_curve(t, s, COFACTOR)[2] for t, s in modular_points(COFACTOR, 20)]
    prior.extend(prior_suyama_invariants())
    for *_, j in curves:
        differences = 1
        for u in prior:
            differences = differences * (j-u) % COFACTOR
        check(gcd(differences, COFACTOR) == 1, "j-invariants meet at a divisor")
        prior.append(j)
    classes = [row[-1] for row in ROWS]
    check(len(set(i for triple in TRIPLES for i in triple)) == 12, "overlapping triples")
    check(all(is_square(prod(classes[i] for i in triple)) for triple in TRIPLES),
          "invalid squareclass relation")
    jacobi_certificate(classes)
    split_counts = [sum(pow(c, (p-1)//2, p) == 1 for c in classes) for p in PRIMES]
    check(split_counts == [8, 8, 10, 6], "changed number of full two-torsion reductions")

    pieces = re.split(r"^=== (\w+) ===\n", gzip.decompress(TRANSCRIPTS.read_bytes()).decode(),
                      flags=re.MULTILINE)
    names = [str(i) for i in range(len(curves))] + list(CONTROLS)
    check(pieces[0] == "" and pieces[1::2] == names, "wrong transcript index")
    logs = dict(zip(names, pieces[2::2]))
    p = PRIMES[2]
    check(pow(classes[2], (p-1)//2, p) == 1, "second control lacks full two-torsion")
    for name, (i, b1, b2, factors) in CONTROLS.items():
        check(all(fmpz(r).is_prime() and e > 0 for r, e in factors), "invalid control order factors")
        a, x, y = (residue(v, p) for v in curves[i][:3])
        order = prod(r**e for r, e in factors)
        check(multiply(order, (x, y), a, p) is None, "wrong control order")
        check(all(multiply(order//r, (x, y), a, p) is not None for r, _ in factors),
              "control point order is smaller")
        residual = [r**e for r, e in factors if r**e > b1]
        check(len(residual) == 1 and residual[0] < b2, "not a stage-two control")
        transcript(logs[name], COFACTOR*p, curves[i], b1, b2, p)
        if args.ecm:
            transcript(None, COFACTOR*p, curves[i], b1, b2, p, args.ecm)
    for i, row in enumerate(curves):
        transcript(logs[str(i)], COFACTOR, row, 3000000, 5706890290, 0)
        if args.ecm:
            transcript(None, COFACTOR, row, 3000000, 5706890290, 0, args.ecm)
    print("16 positive-rank starts with distinct j; four disjoint two-torsion triples.")
    print("For k prime factors of C with multiplicity: at least 4k+3 incidences for even k, 4k+1 for odd k.")
    print("16 complete two-stage runs on C, zero factors; both 74-bit stage-two controls passed.")


if __name__ == "__main__":
    main()
