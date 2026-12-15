"""Exact orbit truncation for degree 1229.

Compile check_1229_exact_orbit.cpp with c++ -O3 -std=c++17.
Supply its executable as the first argument.
"""
import argparse
from math import comb, gcd, lcm
from pathlib import Path
import subprocess

from flint import fmpz

from check_1229_ranked import C, J, KNOWN, STEP, U, require
from check_1229_uniform_order import WHEEL, controls, run, width
from check_degree_1229 import GROUP, PRIMES, check_known_order
from check_factor_base import irreducible, modulus, polynomial

Y, X = 2**29, 2**44
B = 1562025619679251282505169


def counts(backend):
    counts = subprocess.check_output([backend.resolve()], text=True)
    a, b, *values = map(int, counts.split())
    require((a, b) == (28192750, 597116381732) and len(values) == X//Y, "sieve")
    f = [0]+values
    require(all(0 < f[i] <= X//i for i in range(1, len(f))), "smooth counts")
    require(X < J and X < Y*Y and f[1] == 10512063067020, "cutoffs")
    lower = 2*f[1]-X-2*(b-a)-1
    require(lower == 2237763711659 and lower > 2**41, "character estimate")
    mu = [0, 1]+[0]*2047
    for i in range(1, 2049):
        for j in range(2*i, 2049, i):
            mu[j] -= mu[i]

    def pairs(k):
        n = X//k
        require(n*n % 2048 == 0, "tail")
        return sum(mu[j]*f[k*j]**2 for j in range(1, 2049))-n*n//2048

    require(pairs(8) == 1230571239930402532485077 and
            pairs(16) == 331454379748848750020092, "fraction counts")
    require(pairs(8)+pairs(16) == B and 2**80 < B < 2**82 < J*J, "exact cutoff")
    print("Character lower bound", lower, "and signed fraction count at least", B)


def compression():
    require(C*KNOWN == GROUP and STEP == 2458 and gcd(C, KNOWN) == 1, "field")
    require(U == 999914523617577786 and B < 636*STEP*U, "cubing ratio")
    require(3*5*7*11 > 636 and 13**3 > 636, "witness sizes")
    require(28192750-2**13 >= 2*14000000 and (2**13*Y**2)**2 < J**2,
            "composite pairs")
    total = comb(14000000, 2)**2 * 2**24
    require(total > 2**116 and lcm(*range(1, 13))**2*B < total, "quotient size")
    print("Cubing and four additional prime maps suffice by existence.")


def recover(w, field, size, multiple=C):
    """Check the one candidate supplied by a small signed orbit size."""
    p = 1+STEP*size
    if not (0 < STEP*size < B and multiple % p == 0 and fmpz(p).is_prime()
            and w != 1 and w.pow_mod(p, field) == 1):
        raise ValueError("no verified order at this size")
    return p


def product_intervals(backend):
    taps = (27, 50, 77)
    start = width(29) << 36
    require(1+STEP*start == 502212296816697928581121, "previous endpoint")
    require(width(30) == 5947441500 and width(30)//WHEEL*184320 == 1073664000,
            "wheel width")
    for j, expected in [(35, (2790386, 1)), (34, (1394057, 2))]:
        require(start % WHEEL == 0, "wheel shift")
        if backend:
            controls(backend, taps)
            require(run(backend, taps, start, 30, j) == expected, "interval replay")
        start += width(30) << j
        require(gcd(C, 1+STEP*start) == 1, "endpoint")
    end = 1+STEP*start
    require(2**80 < end == 1255660089302257363845121 < B and
            (KNOWN*end)**1000 > 2**366532, "order and orbit")
    print("Product intervals replayed." if backend else "Product interval replay omitted.")


def control():
    field = modulus(1229, (27, 50, 77))
    require(irreducible(field), "pentanomial")
    check_known_order(field)
    p = PRIMES[2]
    require(p-1 == STEP*12*357444374852926367 and fmpz(357444374852926367).is_prime(),
            "known projection")
    require(all(pow(7, (p-1)//q, p) != 1 for q in (2, 3, 1229, 357444374852926367)),
            "generator")
    w = polynomial(2).pow_mod(GROUP//p, field)
    require(recover(w, field, (p-1)//STEP, GROUP) == p, "positive control")
    try:
        recover(w, field, (PRIMES[0]-1)//STEP, GROUP)
    except ValueError:
        return
    raise AssertionError("wrong order accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sieve", type=Path)
    parser.add_argument("--interval", type=Path, help="compiled order interval backend")
    parser.add_argument("--size", type=int)
    parser.add_argument("--taps", type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    counts(args.sieve)
    compression()
    control()
    product_intervals(args.interval)
    if args.size is not None:
        require(0 < args.taps[0] < args.taps[1] < args.taps[2] < 1229, "taps")
        field = modulus(1229, args.taps)
        require(irreducible(field), "field")
        check_known_order(field)
        w = polynomial(2).pow_mod(KNOWN, field)
        print("Verified root order", KNOWN*recover(w, field, args.size))
