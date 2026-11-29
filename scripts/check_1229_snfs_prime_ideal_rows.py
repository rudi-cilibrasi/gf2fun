"""Verify the higher-degree SNFS relations and all their square classes.

Requires python-flint. Each archived row holds d,j,t,a,b and the large-prime
remainders of its rational and algebraic norms. All primes and all exact
square identities are reconstructed independently of the original smoothness sieve.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import gzip
from math import gcd, prod
from pathlib import Path

from flint import fmpz, fmpz_poly

from check_degree_1229 import COFACTOR


DATA = Path(__file__).resolve().parents[1] / "data/degree-1229-snfs-prime-ideal-rows.tsv.gz"
BOUND = 2_000_000


@cache
def factor(n):
    fs = [(int(p), int(e)) for p, e in fmpz(n).factor()]
    assert n > 0 and prod(p**e for p, e in fs) == n
    assert all(fmpz(p).is_prime() for p, e in fs)
    return fs


def large_part(n):
    return prod(p**e for p, e in factor(abs(n)) if p > BOUND)


def valuation_two(n):
    return (n & -n).bit_length() - 1


@cache
def factor_binomial(u, a, b):
    coeffs = [0] * (abs(u) + 1)
    coeffs[0], coeffs[-1] = (a, -b) if u > 0 else (-b, a)
    content, fs = fmpz_poly(coeffs).factor()
    assert prod((f**e for f, e in fs), start=fmpz_poly([content])) == fmpz_poly(coeffs)
    return int(content), [(tuple(map(int, f.coeffs())), int(e)) for f, e in fs]


def check_row(d, row):
    j, t, a, b, rational, algebraic = row
    assert 0 < j < d and gcd(j,d) == gcd(a,b) == 1
    assert 0 < abs(a) <= 70 and 0 < b <= 70 and abs(t) <= 185 and (d*t-j) % 1229 == 0
    assert (rational == 1 or algebraic == 1) and max(rational,algebraic) < 2**44
    assert large_part(a*(1 << max(0,-t)) - b*(1 << max(0,t))) == rational
    assert large_part(a**d - b**d * 2**j) == algebraic
    root = pow(2, pow(d, -1, 1229), COFACTOR)
    assert pow(root,d,COFACTOR) == 2 and pow(root,j,COFACTOR) == pow(2,t,COFACTOR)
    assert gcd(a - b*pow(root,j,COFACTOR), COFACTOR) == 1
    if rational != 1:
        assert fmpz(rational).is_prime()
        return ("rational", rational)
    if algebraic != 1:
        p = algebraic
        assert fmpz(p).is_prime() and gcd(2*d*b, p) == 1
        h = pow(j,-1,d)
        z = pow(a*pow(b,-1,p),h,p) * pow(2,(1-j*h)//d,p) % p
        assert pow(z,d,p) == 2 and b*pow(z,j,p) % p == a % p
        return ("algebraic", p, z)
    return None


def square_factors(d, row):
    j, t, a, b, _, _ = row
    v, w = valuation_two(a), valuation_two(b)
    u = j+d*(w-v)
    content, polynomials = factor_binomial(u, a >> v, b >> w)
    scalar = Fraction(content) / (a - b*Fraction(2)**t)
    theta = d*(v + valuation_two(scalar.numerator) - valuation_two(scalar.denominator)) + min(u,0)
    factors = Counter({("theta",):theta, ("minus",):int(scalar < 0)})
    for n, sign in [(scalar.numerator,1), (scalar.denominator,-1)]:
        for p, e in factor(abs(n)):
            if p != 2:
                factors["p",p] += sign*e
    for polynomial, exponent in polynomials:
        factors["f",polynomial] += exponent
    return factors


def kernel(columns):
    pivots, relations = {}, []
    for i, column in enumerate(columns):
        v, mask = set(column), 1 << i
        while v:
            lead = max(v)
            if lead not in pivots:
                pivots[lead] = (v, mask)
                break
            pivot, other = pivots[lead]
            v ^= pivot
            mask ^= other
        else:
            relations.append(mask)
    return relations


def residue_columns(d, rows):
    cols = [set() for row in rows]
    for p in range(3,458,2):
        if d % p == 0 or not fmpz(p).is_prime():
            continue
        for z in range(1,p):
            if pow(z,d,p) != 2:
                continue
            values = [(a-b*pow(z,j,p))*(a-b*pow(2,t,p)) % p for j,t,a,b,_,_ in rows]
            if 0 in values:
                continue
            for i, value in enumerate(values):
                if pow(value,(p-1)//2,p) != 1:
                    cols[i].add((p,z))
    return cols


def square_root_mod_c(d, mask, rows):
    theta = pow(2, pow(d,-1,1229), COFACTOR)
    exponents = Counter()
    for i, row in enumerate(rows):
        if (mask >> i) & 1:
            exponents.update(row)
    root = 1
    for (kind, *arg), e in exponents.items():
        assert e % 2 == 0
        if kind == "theta":
            value = theta
        elif kind == "minus":
            value = -1
        elif kind == "p":
            value = arg[0]
        else:
            value = 0
            for coefficient in reversed(arg[0]):
                value = (theta*value + coefficient) % COFACTOR
        assert gcd(value, COFACTOR) == 1
        root = root * pow(value, e//2, COFACTOR) % COFACTOR
    return root


def main():
    models = defaultdict(list)
    with gzip.open(DATA, "rt") as source:
        for line in source:
            d,*row = map(int,line.split())
            assert 5 <= d <= 70
            models[d].append(tuple(row))
    full = labels = partial = squares = 0
    for d, rows in models.items():
        assert len(rows) == len(set(rows))
        large = Counter(check_row(d,row) for row in rows)
        full += large.pop(None,0)
        partial += sum(large.values())
        labels += len(large)
        factors = [square_factors(d,row) for row in rows]
        exact = kernel([{key for key,e in f.items() if e % 2} for f in factors])
        upper = kernel(residue_columns(d,rows))
        assert len(upper) == len(exact)
        # Both square roots of 1 give only trivial gcds.
        assert all(square_root_mod_c(d, mask, factors) in (1,COFACTOR-1) for mask in exact)
        squares += len(exact)
    assert (len(models), full, partial, labels, squares) == (63, 470, 1105, 506, 794)
    print(f"{full} fully smooth rows, {partial} partials, {labels} large labels, "
          f"{partial-labels} independent cancellations, {squares} trivial square classes")


if __name__ == "__main__":
    main()
