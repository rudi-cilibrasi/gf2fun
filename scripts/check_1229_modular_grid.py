"""Verify 271 more modular parameters. Pass --ecm PATH to replay all 813 probes."""
import argparse
import gzip
from collections import Counter
from math import gcd
from pathlib import Path

from gmpy2 import jacobi

from check_1229_mixed_modular_ecm import (
    COFACTOR, N, ROWS, add, audit, check, curve, division, mixed_points, modular_points,
    modular_seed, multiply, prior_suyama_invariants, probes, specializations, specialize,
    torsion_curve, twists,
)

DATA = Path(__file__).resolve().parents[1]/"data"/"degree-1229-modular-grid.log.gz"
BOUNDS = 2_000_000, 2_500_000_000


def grid(n):
    s = modular_seed(n, pow(2, pow(6, -1, N), n))
    a = division(2, 3, n)
    # The first archived mixed point is S+T.
    t = add(next(mixed_points(n)), (s[0], -s[1] % n), a, n)
    multiples = [None] + [multiply(j, t, a, n) for j in range(1, 16)]
    for i in range(1, 16):
        left = multiply(i, s, a, n)
        for j in range(-15, 16):
            if j == 0 or gcd(i, j) != 1 or (i <= 5 and 1 <= j <= 4):
                continue
            x, y = multiples[abs(j)]
            yield add(left, (x, y if j > 0 else -y % n), a, n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path)
    args = parser.parse_args()
    logs = gzip.decompress(DATA.read_bytes()).decode().split("=== next ===\n")
    check(len(logs) == 813, "wrong transcript count")
    n = COFACTOR
    prior = list(prior_suyama_invariants())
    prior.extend(curve(row)[-1] for row in ROWS)
    prior.extend(torsion_curve(t, s, n)[2] for t, s in modular_points(n, 20))
    prior.extend(j for a, b, j in specializations(n, 6))
    prior.extend(specialize(n, point)[2] for point in mixed_points(n))
    check(len(prior) == 1638, "prior curve count")
    signs = Counter()
    for k, point in enumerate(grid(n), 21):
        a, b, _ = specialize(n, point)
        signs[tuple(jacobi(d, n) for _, _, _, d in twists(n, a, b, k))] += 1
        rows = list(probes(n, point, k))
        check(len(rows) == 3, "missing probe")
        j = rows[0][2]
        product = 1
        for old in prior:
            product = product*(j-old) % n
        check(gcd(product, n) == 1, "repeated invariant modulo a cofactor prime")
        prior.append(j)
        for i, row in enumerate(rows):
            audit(logs[3*(k-21)+i], n, row, BOUNDS, 0, args.ecm)
    check(len(prior) == 1909, "new curve count")
    check(signs == {(1, 1, 1): 83, (-1, -1, 1): 65, (1, -1, -1): 64, (-1, 1, -1): 59},
          "twist character counts")
    check(sum(signs.values()) - signs[1, 1, 1] > 14 * 13, "insufficient mixed triples")
    print("Verified 271 new modular parameters and 813 unit products.")


if __name__ == "__main__":
    main()
