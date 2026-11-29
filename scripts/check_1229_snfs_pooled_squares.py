"""Verify the complete square space of the 1,575 SNFS rows in the pure radical tower.

Run with python-flint. Add --local to reconstruct every individual pooled result
through degree 126 from the rows alone.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import gzip
from math import gcd, lcm

from flint import fmpz

import check_1229_snfs_prime_ideal_rows as source


CHARACTERS = source.DATA.with_name("degree-1229-snfs-pooled-characters.tsv.gz")
C = source.COFACTOR


def factors(D, d, row):
    """Express the row at T=2^(1/D) via X^n-c with c positive rational."""
    j, t, a, b, _, _ = row
    assert D % d == 0
    v, w = source.valuation_two(a), source.valuation_two(b)
    m = j + d * (w-v)
    odd_a, odd_b = a >> v, b >> w
    if m > 0:
        c, lead = Fraction(odd_a, odd_b), -odd_b
    else:
        c, lead = Fraction(odd_b, odd_a), odd_a
    n = abs(m) * (D//d)
    scalar = Fraction(lead) / (a-b*Fraction(2)**t)
    power = D * (v + source.valuation_two(scalar.numerator)
                 - source.valuation_two(scalar.denominator)) + (D//d)*min(m, 0)
    factors = Counter({("theta",): power, ("sign",): int(scalar < 0)})
    for integer, sign in [(scalar.numerator, 1), (scalar.denominator, -1)]:
        for p, e in source.factor(abs(integer)):
            if p != 2:
                factors["prime", p] += sign*e
    if c > 0:
        factors["binomial", n, c] += 1
    else:
        factors["binomial", 2*n, c*c] += 1
        factors["binomial", n, -c] -= 1
    return factors


def square_masks(rows):
    return source.kernel([{key for key, e in f.items() if e % 2} for f in rows])


def check_roots(D, rows, dependencies):
    theta = pow(2, pow(D, -1, 1229), C)

    @cache
    def value(key):
        kind, *args = key
        if kind == "theta":
            x = theta
        elif kind == "sign":
            x = -1
        elif kind == "prime":
            x, = args
        else:
            n, c = args
            x = pow(theta, n, C) - c.numerator * pow(c.denominator, -1, C)
        assert gcd(x, C) == 1
        return x % C

    def evaluate(f, divisor):
        result = 1
        for key, e in f.items():
            assert e % divisor == 0
            result = result*pow(value(key), e//divisor, C) % C
        return result

    for f in rows:
        assert evaluate(f, 1) == 1
    for mask in dependencies:
        exponents = Counter()
        while mask:
            bit = mask & -mask
            exponents.update(rows[bit.bit_length()-1])
            mask ^= bit
        assert evaluate(exponents, 2) == 1


def character_rank(D, originals, characters, target):
    pivots = {}
    degrees = {d for d, _ in originals}
    for p, z in characters:
        assert p > 2 and fmpz(p).is_prime() and D % p != 0 and pow(z, D, p) == 2
        powers = {d: pow(z, (D//d) % (p-1), p) for d in degrees}
        residues = {t*t % p for t in range(1, (p+1)//2)}
        column = 0
        for i, (d, (j, t, a, b, _, _)) in enumerate(originals):
            n = (a - b*pow(powers[d], j, p)) * (a - b*pow(2, t, p)) % p
            if n == 0:
                break
            if n not in residues:
                column |= 1 << i
        else:
            while column:
                j = column.bit_length()-1
                if j not in pivots:
                    pivots[j] = column
                    break
                column ^= pivots[j]
            if len(pivots) == target:
                return len(pivots)
    return len(pivots)


def all_characters(D, bound):
    for p in range(3, bound+1, 2):
        if fmpz(p).is_prime() and D % p:
            for z in range(1, p):
                if pow(z, D, p) == 2:
                    yield p, z


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", action="store_true")
    args = parser.parse_args()
    originals = []
    with gzip.open(source.DATA, "rt") as handle:
        for line in handle:
            d, *row = map(int, line.split())
            originals.append((d, tuple(row)))
    originals.sort(key=lambda v: v[0])
    degrees = sorted({d for d, _ in originals})
    assert len(originals) == len(set(originals)) == 1575
    assert degrees == list(range(8, 71))
    L = lcm(*degrees)
    characters = defaultdict(list)
    with gzip.open(CHARACTERS, "rt") as handle:
        for line in handle:
            m, p, z = map(int, line.split())
            characters[m].append((p, z))
    assert set(characters) == {1, 2}
    for m, expected, within, bound in [(1, 930, 856, 55871), (2, 931, 857, 56807)]:
        D = m*L
        rows = [factors(D, d, row) for d, row in originals]
        dependencies = square_masks(rows)
        assert len(dependencies) == expected
        separate = sum(len(square_masks([f for (dd, _), f in zip(originals, rows) if dd == d]))
                       for d in degrees)
        assert separate == within
        check_roots(D, rows, dependencies)
        upper = len(rows) - expected
        assert len(characters[m]) == upper and max(p for p, z in characters[m]) == bound
        assert character_rank(D, originals, characters[m], upper) == upper
        print(f"D={D}: {expected} squares, {expected-within} mixed dimensions, "
              f"character rank {upper}, all basis roots +1.")
    if args.local:
        totals = Counter()
        for D in range(8, 127):
            group = [(d, row) for d, row in originals if D % d == 0]
            if not group:
                continue
            rows = [factors(D, d, row) for d, row in group]
            dependencies = square_masks(rows)
            check_roots(D, rows, dependencies)
            target = len(group)-len(dependencies)
            assert character_rank(D, group, all_characters(D, 1433), target) == target
            separate = sum(len(square_masks([f for (dd, _), f in zip(group, rows) if dd == d]))
                           for d in {d for d, _ in group})
            totals.update(fields=1, rows=len(group), squares=len(dependencies), mixed=len(dependencies)-separate)
        assert totals == dict(fields=108, rows=5712, squares=3131, mixed=247)
        print("D <= 126: 108 fields, 5712 row incidences, 3131 square dimensions, 247 mixed.")


if __name__ == "__main__":
    main()
