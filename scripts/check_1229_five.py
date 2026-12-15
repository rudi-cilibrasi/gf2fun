"""Check explicit relative quintics and the trace sieve for primitive factors.

Use the degree_1229_dyadic and check_1229_free_lines executables.
The optional export is the explicit reduction, not an individual order certificate.
"""
import argparse
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import subprocess

from check_1229_hermitian_descent import K, T, F, element, bits
from check_1229_three_blocks import require, verify
from check_factor_base import polynomial
from period_coordinate import mask_of

CASES = [(40759769, 100, 3), (48649005, 100, 3), (44559258, 100, 3)]


def obstruction(t, y, kind):
    """Return g^3 and h for the compact quartic with mark y."""
    z = T
    rem = [[K.one(), K.zero()]]
    for i in range(6):
        a, b = rem[-1]
        rem.append([b * z, a + b * t])

    def col(*indices):
        return [sum((rem[i][j] for i in indices), K.zero()) for j in (0, 1)]
    a, b, c = (y ** 1024, y, F.one()) if kind == 0 else (y, y ** 5 + y ** 2 + 1, y ** 3 + y)
    cols = [col(6, 3, 1), col(5, 2, 0), col(4, 2), col(3, 1)]
    for l, k in zip(cols, [a * b, b, a * c, c]):
        l.append(K([k]))

    def det(v):
        return sum((x[0] * w[1] * u[2] for x, w, u in permutations(v)), K.zero())
    A, B, C, D = [det(cols[:i] + cols[i + 1:]) for i in range(4)]
    L4 = A
    L3 = B + t * L4
    L2 = C + t * L3 + z * L4
    L1 = A + D + t * L2 + z * L3
    L0 = B + C + t * L1 + z * L2
    require(B == z * L0 and A + D == z * L1 + t * L0, 'inexact quartic division')
    g = L2 ** 2 + L3 * L1
    h = L3 ** 2 * L0 + L1 ** 2 * L4 + L3 * L2 * L1
    return (g ** 3, h)


def specialization():
    for kind, leading in enumerate([152925, 655458]):
        n, h = obstruction(element(2), element(3), kind)
        m, r = obstruction(element(2), element(4), kind)
        N, D = n*r**2+m*h**2, h*r
        w = (N.derivative()**2+N*D.derivative()**2) % D
        require((N.degree(), D.degree(), w.degree(), bits(w.leading_coefficient()))
                == (46, 22, 21, leading), "specialized remainder")


def bounds():
    q, S = 1024, 2**50
    Q = S**2
    d = 24*q*(q*q-1)
    genus2 = 2+d*(3+Fraction(2, q-1))
    rho = Fraction(1, 36871)+Fraction(1, 46703)
    # The global bound on bad full-degree elements for primes above 2^71.
    M = 14*(Fraction(Q+1, 2**71)+1227*S+2)
    # Inner lines, with the short cyclic distance in the orbit test.
    collisions = 7+1029+2058*(50+2*S-2)+200*2**32
    small = 1029*(Q+1)*rho+2*S*(1029*genus2+2*1229*d)
    limit = Fraction(2, 5)
    inner = (Q+1-genus2*S-small)/d - collisions - M*(1+limit)
    require(inner > 2**60, "inner line count")
    # A normalized second moment for each type, summed over exceptions.
    require(191*6*1050+24*1050 < 2**21, "minor degree")
    variance = Fraction(160, S)+2**21/M
    removed = 8*Q**2*variance/limit**2+2**20*Q
    outer_collisions = 7+4*101*1025*(1+Q)+400*2**32
    outer_failures = 1029*(Q**2+1)*(rho+Fraction(14, 2**71))+16*Q*(1029*genus2+2*1229*d)
    outer = (Q**2+1-genus2*Q-outer_failures)/d - outer_collisions - removed
    print("available inner and outer", int(inner), int(outer), flush=True)
    require(outer > 2**164 and 9*1029**2 == 9529569 < 2**32, "outer line count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--check", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--row", type=int, choices=(1, 2, 3))
    parser.add_argument("--export", type=Path)
    parser.add_argument("--log", type=int)
    args = parser.parse_args()
    if args.row is None and (args.log is not None or args.export):
        parser.error("select a row for logarithm verification or export")
    specialization()
    bounds()
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-five.json"
    rows = json.loads(path.read_text())
    require(len(rows) == 3, "row count")
    seen = set()
    for i, row in enumerate(rows):
        if args.row is not None and i+1 != args.row:
            continue
        masks = verify(args, row, i, CASES)
        require(seen.isdisjoint(masks), "shared quintic")
        seen.update(masks)
        del masks
        A = polynomial(int(row["numerator"], 16))
        parents = sorted(mask_of(p) for p, _ in A.factor()[1])
        text = "".join(f"{p} 0\n" for p in parents)
        proc = subprocess.run([args.check.resolve()], text=True, input=text,
                              stdout=subprocess.PIPE, check=True)
        require(proc.stdout == "".join(f"{p} 1\n" for p in parents), "geometry")
        print(i+1, "three initial geometric tests passed", flush=True)


if __name__ == "__main__":
    main()
