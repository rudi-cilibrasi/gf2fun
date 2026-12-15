"""Decide primitivity given a true signed orbit size for the specified prime maps.

--size M takes the number of signed classes, before multiplication by 2458.
Large intervals, especially for --bits 29, can require prohibitive work.
An incorrect size can give an incorrect decision.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly

from check_1229_arbitrary_return import field, prime
from check_1229_map_digits import primes
from check_1229_narrow_orders import J
from check_1229_ranked import C, GROUP, KNOWN, PRIMES, STEP, require
from check_degree_1229 import check_known_order

R = 32
T = 15080
ROWS = {
    29: (798, 25135307371280892341818),
    36: (836, 89243435910),
    40: (851, 2778050),
    44: (863, 752),
    46: (868, 23),
    47: (871, 5),
    72: (905, 1),
}


def bins_for(bits):
    """Assign costs by rank. Only cumulative prime count bounds are needed."""
    bins = Counter((p**R-1).bit_length() for p in primes(2**16))
    last = sum(bins.values())
    for i in range(16*R+1, bits*R+1):
        x = int(fmpz(2**i).root(R))
        count = max(last, x*R*1000000//(i*693148-R*1000000))
        bins[i] = count-last
        last = count
    return bins


def series(bins, n):
    """Divide and conquer for the logarithmic derivative recurrences."""
    weights = [0]*(n+1)
    for k, num in bins.items():
        for j in range(k, n+1, k):
            weights[j] += num*k

    def build(sign):
        v = [1]+[0]*n

        def go(i, j):
            if j-i < 32:
                for b in range(max(1, i), j):
                    v[b] += sign*sum(weights[b-a]*v[a] for a in range(i, b))
                    v[b], rem = divmod(v[b], b)
                    require(rem == 0, "coefficient divisibility")
                return
            mid = (i+j)//2
            go(i, mid)
            block = fmpz_poly(v[i:mid])*fmpz_poly(weights[:j-i])
            for k in range(mid, j):
                v[k] += sign*int(block[k-i])
            go(mid, j)

        go(0, n+1)
        return v

    a = build(1)
    d = fmpz_poly(build(-1))
    require((fmpz_poly(a)*d).truncate(n+1) == 1, "inverse series")
    for i in range(1, n+1):
        a[i] += a[i-1]
    return [int(i) for i in (d*fmpz_poly([x*x for x in a])).truncate(n+1)]


def bound(bits):
    z = Fraction(1, 3)
    upper = 2*(sum(z**i/i for i in range(1, 15, 2))+z**15/(15*(1-z*z)))
    require(upper < Fraction(693148, 1000000), "logarithm bound")
    require(2**(2*T) < C**R < 2**(2*T+2) and J > 2**72 and J**13 > C,
            "field size")
    f = series(bins_for(bits), T)
    low = f[T]+f[T-R]
    exponent, length = ROWS[bits]
    require(2**exponent < low < 2**(exponent+1) and low*J*J > C, "orbit bound")
    require((11*C+J*low-1)//(J*low) == length, "window")
    if bits >= 47:
        require(low*J > C, "direct cutoff")
    print(bits, "lower exponent", exponent, "window", length)
    return low


def hits(n, first, last, width_limit=2**16):
    """Return distinct prime divisors of n hitting the interval, all terms < J^2."""
    found = set()

    def inspect(lo, hi):
        if hi-lo < 64:
            for i in range(lo, hi):
                p = gcd(n, i)
                if p > 1:
                    require(prime(p), "multiple factors in one term")
                    found.add(p)
            return
        ctx = fmpz_mod_poly_ctx(n)
        width = min(width_limit, isqrt(hi-lo))

        def block(a, b):
            if b-a == 1:
                return ctx([a, 1])
            mid = (a+b)//2
            return block(a, mid)*block(mid, b)

        poly = block(0, width)
        end = hi-(hi-lo) % width
        for start in range(lo, end, width*width):
            offsets = range(start, min(end, start+width*width), width)
            values = poly.multipoint_evaluate([i % n for i in offsets])
            for i, v in zip(offsets, values):
                p = gcd(n, int(v))
                if p > 1:
                    if prime(p):
                        found.add(p)
                    else:
                        inspect(i, i+width)
        if end < hi:
            inspect(end, hi)

    if first <= last:
        inspect(first, last+1)
    return sorted(found)


def decide(w, f, n, floor, cap, size, low):
    require(1 <= size and STEP*size < n and low*floor**2 > n, "input range")
    h = STEP*size
    if h < low:
        return False, None
    if h*floor >= n:
        return True, None
    first = n*(floor-cap)//(floor*h)+1
    last = n//h
    for p in hits(n, first, last):
        if w.pow_mod(n//p, f) == 1:
            return False, p
    return True, None


def controls():
    p, q = PRIMES[:2]
    n = p*q
    x, f = field((27, 50, 77))
    w = x.pow_mod(GROUP//n, f)
    # All units are generated in the control by taking all unit residues.
    require(w.pow_mod(n, f) == 1 and w.pow_mod(p, f) != 1 and w.pow_mod(q, f) != 1,
            "control order")
    for y, h, expected in [(w, (p-1)*(q-1), (True, None)),
                            (w.pow_mod(p, f), q-1, (False, p)),
                            (w.pow_mod(q, f), p-1, (False, q))]:
        require(decide(y, f, n, p-1, 1, h//STEP, 30000) == expected, "order control")
    # A proper divisor of the full orbit tests a spurious candidate.
    require(decide(w, f, n, p-1, 1, (q-1)//STEP, 30000) == (True, None),
            "spurious missing prime")
    require(hits(n, p-7, q+2) == [p, q] and hits(n, p+1, q-1) == [], "product tests")
    require(hits(n, q-5, q+5100, 256) == [q], "endpoint")
    print("Primitive and two missing-prime controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=ROWS)
    parser.add_argument("--size", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    controls()
    for bits in ([args.bits] if args.bits else ROWS):
        low = bound(bits)
    if args.size is not None:
        require(args.bits is not None, "specify --bits with --size")
        x, f = field(args.taps)
        check_known_order(f)
        result, missing = decide(x.pow_mod(KNOWN, f), f, C, J, 11, args.size, low)
        print("Primitive assuming the supplied orbit size", result)
        if missing:
            print("Verified missing prime", missing)
