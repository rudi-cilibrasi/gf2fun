"""Verify the smallest circle-trace orders and monomial lifts of every sparse root.

Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_monomial_circle_lifts.py. The generator certificate and
the known prime-index census have separate replays in this repository.
"""
import csv
import gzip
import hashlib
import json
from collections import Counter
from functools import cache
from math import gcd, prod

from flint import fmpz

from check_1229_cubic_constant_descent import field_context
from check_1229_seroussi_circle_lifts import circle_order_index
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_factor_base import DATA

N = 1229
G = (1 << N) - 1
Q = G + 2
P1, P2 = 36871, 46703


def orbit_classes(p):
    """Use the least residue to name each orbit of doubling modulo p."""
    classes = {}
    for k in range(1, p):
        if k in classes:
            continue
        j = k
        for _ in range(N):
            if j in classes:
                raise ArithmeticError("short or repeated Frobenius orbit")
            classes[j] = k
            j = 2*j % p
        if j != k:
            raise ArithmeticError("Frobenius orbit does not close")
    return classes


def minimum_cover(masks, target):
    """Exact set cover on at most 38 multiplicative Frobenius classes."""
    @cache
    def possible(uncovered, remaining):
        if not uncovered:
            return True
        if not remaining:
            return False
        first = uncovered & -uncovered
        return any(possible(uncovered & ~mask, remaining-1) for mask in masks if mask & first)

    return next(k for k in range(1, len(masks)+1) if possible(target, k))


def circle_classes(g, p, primes, expected):
    classes = orbit_classes(p)
    reps = sorted(set(classes.values()))
    u = g**(G//p)
    if u.is_one() or not (u**p).is_one():
        raise ArithmeticError("the reference element does not have order p")
    orders = {}
    traces = {}
    for j in reps:
        t = u**j
        traces[j] = int(t.trace())
        orders[j] = circle_order_index(t, Q, primes) if (1/t).trace() else 0
    if Counter(orders.values()) != expected:
        raise ArithmeticError(f"incorrect circle indices over the order-{p} subgroup")

    def masks(signed):
        return [sum(1 << i for i, j in enumerate(reps)
                    if any(orders[classes[s*j*m % p]] == 1 for s in signed)) for m in reps]

    full = (1 << len(reps))-1
    actual_minima = tuple(minimum_cover(masks(signs), full) for signs in [(1,), (1,-1)])
    if actual_minima != ((4,2) if p == P1 else (6,4)):
        raise ArithmeticError("incorrect minimum cover")
    if p == P1 and not all(any(orders[classes[m*j % p]] == 1 for m in (13,-13,31,-31))
                            for j in reps):
        raise ArithmeticError("the common two-multiplier cover misses a first-prime class")
    print(f"Order {p}: {dict(sorted(expected.items()))}, minimum covers {actual_minima}.", flush=True)
    return classes, orders, traces


def sparse_exceptions(classes, orders, traces):
    if hashlib.sha256(gzip.decompress(SUPPORTS.read_bytes())).hexdigest() != SUPPORT_DIGEST:
        raise ArithmeticError("support table digest mismatch")
    with gzip.open(SUPPORTS, "rt") as stream:
        census = list(csv.DictReader(stream))
    if len(census) != 319583 or any(int(r["missing_mask"]) not in (0,1,2) for r in census):
        raise ArithmeticError("unexpected size or failure mask in the prime-index census")
    missing = [tuple(int(r[k]) for k in ("a","b","c")) for r in census if int(r["missing_mask"]) == 1]
    if len(missing) != 5:
        raise ArithmeticError("unexpected first-prime exceptions")

    # Distinct signatures identify every conjugacy class in mu_p minus 1.
    p = P2
    reps = sorted(orders)
    powers = range(1, 40, 2)
    reference = {tuple(traces[classes[k*j % p]] for k in powers): j for j in reps}
    if len(reference) != len(reps):
        raise ArithmeticError("the reference trace signatures do not distinguish all classes")
    exceptional_classes = []
    for taps in missing:
        field, _ = field_context(N, (1 << N) + 1 + sum(1 << k for k in taps))
        r = field.gen()
        u = r**(G//p)
        if u.is_one() or not (u**p).is_one() or not (r**(G//P1)).is_one():
            raise ArithmeticError("the exceptional root has incorrect prime projections")
        key = tuple(int((u**k).trace()) for k in powers)
        exceptional_classes.append(reference[key])
    def covers(ms):
        return all(any(orders[classes[j*s*m % p]] == 1 for s in (-1,1) for m in ms)
                   for j in exceptional_classes)
    if not covers((13,31)) or any(covers((m,)) for m in reps):
        raise ArithmeticError("incorrect signed cover on the exceptional supports")


def check():
    primes = json.loads((DATA / "degree-2458-projective-orders.json").read_text())["relative_primes"]
    if len(set(primes)) != 4 or prod(primes) != Q or not all(fmpz(p).is_prime() for p in primes):
        raise ArithmeticError("incomplete factorization of the circle order")
    if not all(fmpz(p).is_prime() and G % p == 0 and G % (p*p) for p in (P1,P2)):
        raise ArithmeticError("invalid small prime components of the base group")
    # Every divisor of G is 1 mod 2n: this holds for each prime by ord_p(2)=n.
    divisors = [a for a in range(1, P1*P2+1, 2*N) if G % a == 0]
    if divisors != [1, P1, P2, P1*P2]:
        raise ArithmeticError("an earlier possible trace order was omitted")
    mask = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    field, _ = field_context(N, mask)
    g = field.gen()
    circle_classes(g, P1, primes, {0:15, 1:12, 3:3})
    classes, orders, traces = circle_classes(g, P2, primes, {0:23, 1:9, 3:6})
    sparse_exceptions(classes, orders, traces)
    for p in (P1,P2):
        for m in (13,-13,31,-31):
            if gcd(1+m*(G//p), G) != 1:
                raise ArithmeticError("a lifted trace exponent changes the base order")
    for exponent, order in [(3*(G//(P1*P2)), P1*P2), (21, G)]:
        if G//gcd(exponent,G) != order or circle_order_index(g**exponent, Q, primes) != 1:
            raise ArithmeticError("incorrect extremal trace witness")
    print("All 639166 sparse inputs admit the signed multipliers 13 and 31.")
    print(f"The first three circle-trace orders are {P1}, {P2} and {P1*P2}; the maximum is 2^1229-1.")


if __name__ == "__main__":
    check()
