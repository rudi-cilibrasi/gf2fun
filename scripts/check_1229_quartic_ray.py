"""Verify the common quartic for the least primitive-edge triangle models."""
from itertools import combinations
from math import gcd

from check_1229_frobenius_curves import smooth_torus_points
from check_1229_grid24 import read_supports, require
from check_degree_1229 import GROUP, KNOWN, PRIMES, check_known_order
from check_factor_base import irreducible, modulus, polynomial

N = 1229
ROWS = {
    (293, 343, 786): (293, -443, -393),
    (295, 418, 762): (418, -467, -172),
    (314, 355, 396): (314, 41, 437),
}


def triangles():
    # Generate all possible supports before filtering for irreducibility.
    supports = set(read_supports())
    for d in (5, 7):
        found = []
        for c in range(1, N):
            if gcd(c*(N-c), d) != 1:
                continue
            interior = []
            for i in range(1, d):
                for j in range(1, d-i):
                    t, rem = divmod(i*c+j*N, d)
                    if rem == 0:
                        interior.append(t)
            for a, b in combinations(interior, 2):
                row = tuple(sorted((a, b, c)))
                if row in supports:
                    found.append((row, c))
        expected = [] if d == 5 else [(t, c) for t, (c, _, _) in ROWS.items()]
        require(sorted(found) == expected, "triangle census")
        print("Normalized area", d, "matches", found)


def quartic():
    # x^3 + y + xy + x^2 y + xy^3. Add the origin and two points at infinity.
    require([smooth_torus_points([8, 7, 0, 2], i)+3 for i in range(1, 4)] == [3, 3, 12],
            "point counts")
    require([u*b-v*a for (_, u, v), (_, a, b) in combinations(ROWS.values(), 2)] ==
            [-107335, -177478, -197027], "pair determinants")
    for taps, (c, u, v) in ROWS.items():
        weights = sorted([3*u, v, u+v, 2*u+v, u+3*v])
        require([i-weights[0] for i in weights] == [0, *taps, N], "wrong projection")
        require(gcd(u, v) == 1 and
                sorted([3*u-weights[0], v-weights[0], u+3*v-weights[0]]) == [0, c, N],
                "wrong vertices")
        values = [v-3*u, -3*v+2*u, 2*v+u]
        require(sum(max(i, 0) for i in values) == N and
                all(gcd(i, GROUP) == 1 for i in values), "divisor calculation")
        # Orders at A, B, C of x and y, read from the three coordinate lines.
        dx, dy = (1, -3, 2), (3, -2, -1)
        require([v*i-u*j for i, j in zip(dx, dy)] == values, "place equation")
        for (l, m), target, exponent in zip(
                [(-2, 3), (-3, 1), (1, 2)],
                [[7, 0, -7], [0, 7, -7], [7, -7, 0]],
                [-values[1], values[0], values[2]], strict=True):
            require([l*i+m*j for i, j in zip(dx, dy)] == target and l*u+m*v == exponent,
                    "boundary multiple")
        f = modulus(N, taps)
        require(irreducible(f), "reducible support")
        check_known_order(f)
        x = polynomial(2)
        cross = []
        for other, (_, a, b) in ROWS.items():
            if taps != other:
                det = u*b-v*a
                require(gcd(det, GROUP) == 1, "singular pair")
                cross.append(1+x.pow_mod(det % GROUP, f))
        for exponent in [KNOWN, *(GROUP//p for p in PRIMES)]:
            images = [y.pow_mod(exponent, f) for y in cross]
            require(images[0] != images[1] and 1 not in images, "cross values")
        print(taps, "boundary valuations", values)


if __name__ == "__main__":
    triangles()
    quartic()
