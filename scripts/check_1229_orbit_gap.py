"""Exact arithmetic for the smooth fraction criterion for degree 1229."""
import argparse
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from secrets import randbelow

from flint import fmpz

from check_1229_ranked import C, E, J, KNOWN, STEP, require
from check_degree_1229 import GROUP, PRIMES

SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def tail(k):
    # Fractional parts from the powers of small primes, then the cost
    # of excluding 40 primes and the two factorial/tail error terms.
    t = 2**k
    r = 2**(k//2)
    return 2+F(3*k*r, t)+F(k, r)+F(40*k+2*(k+2), t)


def weight(m, loss=3):
    f = [F(1)]*(m+1)
    for j in range(m+1, 473):
        f.append(sum(f[j-i] for i in range(12, m-loss))/j)
        require(0 < f[j] <= f[j-1], "monotonicity")
    return f


def sample():
    # The j-th interval gets weight j before rejection.
    while True:
        r = randbelow(sum(range(13, 73)))
        for j in range(13, 73):
            if r < j:
                break
            r -= j
        lo = 1 << (j-1)
        n = lo+randbelow(lo)
        if randbelow(n) < lo and fmpz(n).is_prime():
            return n


def generators(union):
    small = [p for p in range(2, 4097) if fmpz(p).is_prime()]
    require(len(small) == 564 and union < F(49, 100), "base after omissions")
    require(C*weight(72, 6)[472]**2 > 400*2**889, "robust count")
    previous = total = 0
    for t, b, steps in [(324, 32, 65), (655, 16, 83), (772, 8, 39),
                        (845, 4, 37), (870, 2, 25)]:
        require(2**t*lcm(*range(1, b+1))**12 <= 2**889, "preimage size")
        require(2**previous*b**steps >= 2**t, "growth")
        previous = t
        total += steps
    require(total == 249 and len(small)+total == 813, "prime count")
    require(13*74 < 12*81 and 2**(249+128)*53**14000 < 54**14000, "sampling")
    return small


def compression(small):
    require(E == 11204252462017780 and (10**7)**3 > 1000*E, "large primes")
    odd = [p for p in small if 2 < p < 1000]
    rows = []
    for k in range(1, 13):
        n, cost = 0, (STEP*E)**k
        while cost*odd[n//k] < C:
            cost *= odd[n//k]
            n += 1
        rows.append((4*k+n, odd[n//k]))
    require(rows == [(119, 643), (131, 307), (138, 193), (142, 137),
                     (143, 101), (142, 73), (140, 61), (137, 47),
                     (132, 37), (126, 29), (118, 19), (108, 17)], "compression")
    print("At most", max(r for r, p in rows), "prime generators needed")


def sample_units():
    for _ in range(13):
        a = randbelow(C)
        while gcd(a, C) != 1:
            a = randbelow(C)
        yield a


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="print a randomized prime list")
    parser.add_argument("--units", action="store_true", help="print 13 uniform units")
    args = parser.parse_args()
    require(C*(J-12) > J*2**942 and 942-870 == 72, "unit group threshold")
    require(prod(1+F(10, 1+10*j) for j in range(12)) == 121 and
            121**10 * 2**1280 < 2**(72*19), "sublattice sum")
    require(KNOWN == prod(PRIMES) and C*KNOWN == GROUP and gcd(C, KNOWN) == 1,
            "order decomposition")
    require(STEP == 2458 and 2**52 < J and 2**942 < C < 2**943, "cofactor inputs")
    require(all(tail(k) < 3 for k in range(12, 73)), "prime tail errors")
    require(12*40 > 472, "forbidden prime count")
    require(tuple(n for n in range(2, 48) if all(n % i for i in range(2, isqrt(n)+1)))
            == SMALL, "small primes")
    union = sum(F(1, p*p) for p in SMALL) + F(1, SMALL[-1]) + F(80, 4096)
    require(union < F(1, 2) and (1-union)*F(2, 3)*F(3, 4) > F(1, 4),
            "base density")
    f = weight(52)
    density = f[472]**2/4
    require((J-1)*density > 1, "uniform gap")
    require(C*density > 2**870 and C < J*2**870, "primitive threshold")
    small = generators(union)
    compression(small)
    print("Primitive orbit cutoff 2^870, separation factor", float(J*density))
    caps = {52: 2, 56: 337, 60: 34936, 64: 1756979, 68: 49671787, 72: 882939020}
    require(2**72 < J and J**13 > C, "units and multiplicity")
    for m in range(52, 73):
        d = weight(m)[472]**2/4
        require(J*d > 1, "first collision")
        if m in caps:
            require(int(J*d)+1 == caps[m], "kernel table")
            print(m, "minimum kernel", caps[m])
        if m == 72:
            require(36*2**24 < J*d-1, "exceptional collisions")
    if args.units:
        print(*sample_units())
    if args.sample:
        print(*small, *(sample() for _ in range(14000)))


if __name__ == "__main__":
    main()
