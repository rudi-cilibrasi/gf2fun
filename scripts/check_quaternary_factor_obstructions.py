"""Verify the quaternary factor-weight obstruction and its finite certificates."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

from flint import fmpz, fq_default_poly_ctx

from check_factor_base import DATA, polynomial
from check_trinomial_norm_scalar_orbits import exact_order


X = polynomial(2)


def factor_count(f):
    unit, terms = f.factor()
    if unit != 1 or any(e != 1 for p, e in terms):
        raise ArithmeticError("expected a monic squarefree polynomial")
    return len(terms)


def run_polynomial(x, a, length):
    return sum((x**(a << i) for i in range(length)), x-x)


def parity_tests():
    ring = fq_default_poly_ctx(2, 2, 'w')
    x = ring.gen()
    omega = ring([ring.base_field().gen()])
    runs = progressions = 0
    for a in range(4, 37, 2):
        for i in range(1, 7):
            m = a << (i-1)
            if m % 4 or m > 120:
                continue
            for b in range(1, m, 2):
                if gcd(a, b) != 1:
                    continue
                for j in range(1, 8):
                    if b << (j-1) >= m:
                        break
                    h = run_polynomial(x, a, i) + run_polynomial(x, b, j)
                    for c in (omega, omega+1):
                        if factor_count(h+c) % 2:
                            raise ArithmeticError(f"unexpected odd two-run factor count at {(a,i,b,j)}")
                        runs += 1
    for a in range(4, 129, 4):
        for b in range(1, a//3+1, 2):
            if 3*b >= a or gcd(a,b) != 1:
                continue
            h = x**a + (1+x**b)*(x**(2*b)+omega)
            if factor_count(h) % 2 != (b == 1 and a % 3 != 0):
                raise ArithmeticError(f"unexpected progression factor parity at {(a,b)}")
            progressions += 1
    print(f"Direct GF(4) factorizations verified {runs} two-run and {progressions} progression parities.")


def sparse_examples():
    ring = fq_default_poly_ctx(2, 2, 'w')
    examples = [
        (24, (1, 3, 4), 6, 1),
        (24, (6, 14, 15), 5, 63),
        (56, (2, 4, 7), 5, 1),
        (56, (6, 28, 29), 5, 1),
    ]
    for n, taps, weight, index in examples:
        mask = (1 << n) + sum(1 << i for i in taps) + 1
        f = polynomial(mask)
        factors = ring(list(map(int, f))).factor()[1]
        if (len(factors) != 2 or any(k != 1 or p.degree() != n//2 or
                sum(not c.is_zero() for c in p) != weight for p, k in factors)):
            raise ArithmeticError(f"incorrect quaternary factors in degree {n}")
        if exact_order(mask)*index != 2**n-1:
            raise ArithmeticError(f"incorrect multiplicative index in degree {n}")
    counts = {}
    for n in (8, 16, 24):
        hist = Counter()
        for size in (1, 3):
            for taps in combinations(range(1, n), size):
                mask = (1 << n) + sum(1 << i for i in taps) + 1
                if exact_order(mask) == 2**n-1:
                    f = ring(list(map(int, polynomial(mask))))
                    h = f.factor()[1][0][0]
                    hist[sum(not c.is_zero() for c in h)] += 1
        counts[n] = (min(hist), hist[min(hist)])
    if counts != {8: (4, 8), 16: (5, 4), 24: (6, 4)}:
        raise ArithmeticError(f"wrong minimum relative weights and counts: {counts}")
    print(f"Verified both primitive degree-56 shapes, the degree-24 examples, and the minima {counts}.")


def periodic_classes():
    allowed = {}
    for degree, expected in ((6, 17), (8, 52), (10, 259)):
        period = (1 << degree) - 1
        roots = X**period + 1
        allowed[period] = bytearray(period)
        for a in range(period):
            if a % 3:
                f = X**((2*a) % period) + X**((a+1) % period) + X**a + X**6 + 1
                allowed[period][a] = f.gcd(roots) == 1
        if sum(allowed[period]) != expected:
            raise ArithmeticError(f"wrong class count for the field of degree {degree}")
    modulus = lcm(*allowed)
    survivors = sum(all(bits[a % period] for period, bits in allowed.items())
                    for a in range(modulus))
    density = Fraction(modulus-survivors, 16*modulus) + Fraction(1, 48)
    if (modulus, survivors, density) != (1826055, 228956, Fraction(2317, 30690)):
        raise ArithmeticError("incorrect periodic intersection")
    print(f"Verified obstruction classes of natural density {density}.")


def single_survivor():
    receipt = json.loads((DATA/'quaternary-factor-obstructions.json').read_text())
    if (receipt['first'], receipt['last']) != (32, 12000):
        raise ValueError("incorrect coverage bounds")
    indices = {32: 5, 5456: 17}
    exceptional = []
    degrees = [n for n in range(32,12001,16) if n % 3]
    for n, d in zip(degrees, receipt['common_factor_degrees'], strict=True):
        f = X**n + X**(n//2+1) + X**(n//2) + X**6 + 1
        if d:
            if not (0 < d < n and (X.pow_mod(1 << d, f) + X).gcd(f).degree() > 0):
                raise ArithmeticError(f"incorrect proper-factor certificate in degree {n}")
        else:
            # Rabin's exact irreducibility test, independent of the original NTL scan.
            if (X.pow_mod(1 << n, f) != X or
                    any((X.pow_mod(1 << (n//int(p)), f) + X).gcd(f) != 1
                        for p, _ in fmpz(n).factor())):
                raise ArithmeticError(f"incorrect irreducible exception in degree {n}")
            group = 2**n - 1
            p = indices[n]
            if group % p or X.pow_mod(group//p, f) != 1:
                raise ArithmeticError(f"incorrect index obstruction at {(n,p)}")
            exceptional.append(n)
    if len(degrees) != 499 or exceptional != list(indices):
        raise ArithmeticError("incomplete one-shape census")
    print("497 proper-factor certificates and both nonprimitive irreducible cases passed.")


if __name__ == '__main__':
    single_survivor()
    periodic_classes()
    sparse_examples()
    parity_tests()
