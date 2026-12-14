"""All two-product identities at degree 1229, and their quadratic lifts.

Run with numpy and python-flint 0.9.0. The support census and the four
certified primes of the relative order are inputs from the earlier checks.
"""
from collections import Counter
from itertools import combinations
import json
from math import gcd, prod

from check_1229_cubic_constant_descent import field_context
from check_1229_seroussi_circle_lifts import circle_order_index
from check_1229_sparse_frobenius import support_table
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N
from check_factor_base import DATA

# a, b, i, j in r^b = (1+t)^i / Q(t)^j, then the excluded twist of zeta
EXPECTED = {
    (310, 609, 919): (310, 609, 1, 1, 2),
    (113, 279, 671): (279, 113, 1, 2, 0),
    (163, 533, 1066): (533, -163, 2, 1, 0),
    (129, 197, 258): (129, -197, 8, 1, 2),
    (2, 4, 1101): (2, -1101, 64, 1, 1),
    (17, 34, 141): (17, -141, 64, 1, 1),
}


def mask(taps):
    return sum(1 << i for i in (0, *taps, N))


def direct():
    """Enumerate normalized shapes with their smaller side at the left."""
    powers = [1 << s for s in range(N.bit_length())]
    lengths = sorted(k*u for k in (1, 3) for u in powers if k*u <= N)
    require(N not in lengths and all(N != u+v for u, v in combinations(lengths, 2)),
            "check same-side endpoints separately")
    for u, v in combinations(lengths, 2):
        if gcd(u, v) == 1:
            for d in range(1, (N-1)//(u+v)+1):
                yield (d*u, d*v, d*(u+v)), None
    for u in powers:
        for v in powers:
            if min(u, v) != 1:
                continue
            for d in range(1, (N-1)//max(u, 2*v)+1):
                taps = (d*u, N-d*v, N-2*d*v)
                if len(set(taps)) == 3:
                    yield tuple(sorted(taps)), (d, N-2*d*v, u, v)


def powers_of(kind):
    x = 1
    while x.bit_length()-1 <= N+3:
        yield x
        x = x ^ (x << 1) ^ ((x << 2) if kind == 2 else 0)


def cancellations():
    """Allow arbitrary spans and positive common-term counts at step one."""
    def combine(x, y):
        m = max(x, y).bit_length()-1
        if m > N+3 or abs(x.bit_count()-y.bit_count()) > 5:
            return
        if m > N:
            # Starts agree (after possible reversal).
            offsets = (0,)
        elif m == N:
            # One side spans the whole interval. Its endpoints must survive.
            offsets = range(y.bit_length()-N, N+1-x.bit_length())
        else:
            offsets = (y.bit_length()-1-N, N+1-x.bit_length())
        for s in offsets:
            left, right = x << max(s, 0), y << max(-s, 0)
            if not (left & right):
                continue
            f = left ^ right
            if f.bit_count() == 5:
                f //= f & -f
                if f.bit_length() == N+1:
                    yield f

    linear = list(powers_of(1))
    for j, q in enumerate(powers_of(2)):
        mixed = q
        for i, l in enumerate(linear):
            if i and j:
                yield from combine(l, q)
            if N <= i+2*j <= N+3:
                yield from combine(mixed, 1)
            if i+2*j < N+3:
                mixed ^= mixed << 1


def representative(f):
    reverse = int(bin(f)[2:][::-1], 2)
    return min(f, reverse)


def check():
    census = {mask(tuple(map(int, row))) for row in support_table().T}
    pairs = {representative(f) for f in census}
    require(len(pairs) == 319583, "duplicate reciprocal pair")
    cancelled = {representative(f) for f in cancellations()}
    require(not cancelled, "additional identity with cancellations")
    shapes = Counter()
    hits = set()
    for taps, relation in direct():
        f = mask(taps)
        key = representative(f)
        shapes[key] += 1
        if key in pairs:
            require(relation is not None, "unexpected singleton")
            d, b, u, v = relation
            if f not in census:
                taps = tuple(N-k for k in reversed(taps))
                b = d*u-N
            hits.add((taps, d, b, u, v))
    print("direct multiplicities", Counter(shapes.values()), "cancellation pairs", len(cancelled))
    require(Counter(shapes.values()) == {1: 4715}, "wrong direct counts")
    require(hits == {(t, *row[:4]) for t, row in EXPECTED.items()}, "identity set changed")
    primes = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(prod(primes) == GROUP+2 and len(set(primes)) == len(primes) == 4,
            "relative factorization")
    for taps, (d, b, i, j, excluded) in EXPECTED.items():
        field, _ = field_context(N, mask(taps))
        r = field.gen()
        t = r**d
        q = t*t+t+1
        require(r**(b % GROUP) * q**j == (1+t)**i and gcd(b, GROUP) == 1,
                "base transfer failed")
        require(gcd(2*j, GROUP+2) == 1, "relative multiplier")
        indices = [circle_order_index(y/q, GROUP+2, primes) for y in (1, (1+t)**2, t*t)]
        require(indices == [3 if k == excluded else 1 for k in range(3)], "wrong twist")
        print(taps, indices)


if __name__ == "__main__":
    check()
