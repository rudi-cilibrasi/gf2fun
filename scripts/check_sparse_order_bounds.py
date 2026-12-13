"""Check the order-bound exponents and the two subfield counts in GF(256)."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd

from check_prescribed_density import powers


def exponents():
    # Write the relation density as L^-a and the energy loss as L^b.
    # Substitute h >= L^(1-a) or h >= L^(1-b/2) into D^j R^(11-j) >= h^12.
    pair = min(Fraction(1, 12 + 5*j) for j in (6, 7))
    triple = min(Fraction(2, 8*j + (11-j) + 1) for j in (6, 7))
    assert (pair, triple) == (Fraction(1, 47), Fraction(2, 61))
    limits = (2/(2-pair), 1+pair/2, 1+triple/2)
    assert limits == (Fraction(94, 93), Fraction(95, 94), Fraction(62, 61))
    for s in limits:
        # Subtract r from the two exponents for the concentrated case.
        assert 2*(s-Fraction(9, 10)) + max(2*s-3, s-2) < 0
    return limits


def line_counts():
    # The order-85 subgroup meets GF(16) in gcd(85, 15) = 5 units.
    base = powers(0x11D)
    m = 85
    index = m // gcd(m, 15)
    roots = [j for j in range(m) if gcd(j, m) == 1]
    independent = collinear = 0
    for n in range(35, 50):
        by_lines = defaultdict(set)
        for j in roots:
            values = [base[(3*j*i) % 255] for i in range(n+1)]
            target = 1 ^ values[n]
            pairs = {}
            for a, b in combinations(range(1, n), 2):
                la, lb = j*a % index, j*b % index
                if la != lb:
                    key = la, lb, values[a] ^ values[b]
                    assert key not in pairs
                    pairs[key] = a, b
            for a, b, c in combinations(range(1, n), 3):
                if gcd(a, b, c, n) > 1 or values[a] ^ values[b] ^ values[c] != target:
                    continue
                lines = {j*i % index for i in (a, b, c)}
                if len(lines) > 1:
                    independent += 1
                    continue
                collinear += 1
                line = lines.pop()
                leading = j*n % index
                assert line != leading
                by_lines[line, leading].add((j, values[n]))
        for entries in by_lines.values():
            assert len({v for _, v in entries}) == 1
            assert len(entries) <= gcd(n, m)
    assert independent and collinear
    return independent, collinear


if __name__ == "__main__":
    print(exponents())
    print(line_counts())
