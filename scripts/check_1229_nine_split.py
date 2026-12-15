"""Deterministic order recovery given a joint return for at least nine factors.

Supply --time M for the raw signed return. Every output is directly checked
without assuming the factor count or validity of M.
"""
import argparse
from fractions import Fraction as F
from math import gcd

from check_1229_signed_split import (
    C, KNOWN, PRIMES, STEP, exact_order, field, partition, require,
)
from check_1229_orbit_gap import tail

J = 7373369697156018593965


def primes(n):
    flags = bytearray([1])*(n+1)
    for p in range(2, n+1):
        if flags[p]:
            yield p
            for i in range(p*p, n+1, p):
                flags[i] = 0


def base():
    loss = sum(F(1, p*p) for p in primes(500))+F(1, 500)
    require(1-F(1, 32)-F(1, 512)-loss+(F(1, 6)-F(1, 32))**2-F(30, 1024) > F(1, 2),
            "large rectangle")
    counts = [0]*512
    for i in range(1, 512):
        running = 0
        for j in range(1, 512):
            running += int(gcd(i, j) == 1)
            counts[j] += running
            if min(i, j) >= 32:
                require(2*counts[j] >= (i+1)*(j+1), "small rectangle")


def weights():
    # Bound log2(p) from above to within 1/16. Round each term up again.
    scale = 2**36
    ps = tuple(primes(2**17))
    for k in range(10, 18):
        n = 2**k
        bound = sum(((p**16).bit_length()*scale+16*(p-1)-1)//(16*(p-1))
                    for p in ps if p <= n)
        require(F(bound, scale)+F(3, 2)+F(k+2+15*k, n)-k < F(9, 4),
                "short prime tail")
    require(all(tail(k) < F(9, 4) for k in range(18, 73)), "long prime tail")


def bounds():
    base()
    weights()
    f = [F(1)]*73+[F(i, 100) for i in (94, 88, 81, 74, 66)]
    for j in range(73, 78):
        require(f[j]**2 <= 1-F(8*(j-72), 72), "base density")
    for j in range(78, 219):
        f.append(min(f[-1], (sum(f[j-i] for i in range(10, 69))+F(3, 4)*f[j-69])/j))
    density = f[218]**2/2+f[217]**2/8
    require(2360*density < 1 < 2361*density and 2361 < STEP and 2**72 < J and C < J**7*2**436,
            "nine factors")
    require(1+(218-78)//10 == 15, "exclusion budget")
    print("Index at most", 1//density, "through 436 bits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    bounds()
    if args.time is not None:
        x, f = field(args.taps)
        factors, last = partition(C, args.time, 2**72)
        print("Last base", last, "verified order", exact_order(x, f, list(PRIMES)+factors))
