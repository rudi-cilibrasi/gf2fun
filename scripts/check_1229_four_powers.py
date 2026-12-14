"""Integer checks for four-power multipliers, primitive runs and the slope sieve.

Use --audit-floor to run the archived prime-floor verifier as well.
"""
import argparse
import gzip
import json
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod

from flint import fmpz

from check_1229_order_358182 import CERT, FLOOR, audit
from check_1229_uniform_order_349 import P, Q, bound, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES

FIELD = 1 << N
ROOTS = 639166*N
GENERAL = KNOWN*FLOOR
PRODUCT = KNOWN*(1+2458*5947441500*2**33)
SEROUSSI = KNOWN*(1+2458*5947441500*2**36)


def slope_count(m):
    # M is a lower bound on the actual subgroup size.
    v = m*m//2
    require(0 < v <= GROUP, "direction count")
    return v


def error(m):
    fourth = (F(2*FIELD, m*m)+3*(isqrt(FIELD)+1))/slope_count(m)
    unit = 10**30
    eps = F(isqrt(isqrt(int(fourth*unit**4)))+1, unit)
    require(eps**4 > fourth, "rounding")
    return eps


def images(m, loss):
    require(0 < loss < 1, "empty sifted set")
    # Inverse mean collision probability, including the diagonal.
    return (1-loss)**2/(F(1, m*m)+F(1, slope_count(m)))


def multipliers(m, height, pairs, shifts, bits):
    count = sum(gcd(i, j) == 1 for i in range(1, height+1, 2)
                for j in range(1, height+1, 2))
    require(count == pairs and 1 <= height < min(PRIMES), "ratio count")
    labels = 1+ROOTS*pairs
    root = isqrt(labels)+1
    loss = F(1, m)+12*(F(labels, FLOOR)+root*error(m))
    active = 1-F(13*shifts*labels, FLOOR)
    require(0 < shifts < FLOOR and active > 0, "shift budget")
    total = images(m, loss)*active/KNOWN
    require(total > 2**bits, "multiplier count")
    print(f"Height {height}, {count} odd ratios, {shifts} shifts, > 2^{bits} starts")


def runs(m, missing, bits, start_bits):
    active = [p for p in PRIMES if p != missing]
    p = min(active)
    eps = error(m)
    loss = F(1, m)+12*(F(1, FLOOR)+eps)
    if missing:
        loss += F(1, missing)+eps
    base = images(m, loss)
    density = (1-F(13, FLOOR))*prod(1-F(1, u) for u in active)
    starts = (1-F(13*(p-1), FLOOR))*prod(1-F(p-1, u) for u in active)
    require(base*density > 2**bits and base*starts > 2**start_bits, "run count")
    print(f"> 2^{bits} primitive, > 2^{start_bits} starts of length {p-1}")


def small_fields():
    """Exercise both full and proper slope sets, excluding residue zero."""
    cases = [(0x11d, 17, 3), (0x409, 11, 3), (0x1053, 13, 3),
             (0x1053, 13, 5), (0x211, 73, 7), (0x11d, 51, 5)]
    full = set()
    for modulus, m, p in cases:
        n = modulus.bit_length()-1
        q = 1 << n
        g = q-1
        require(g % (m*p) == 0 and all(pow(2, i, m) != 1 for i in range(1, n)),
                "inactive prime or spanning hypothesis")
        powers = [1]
        for _ in range(g):
            a = powers[-1]*2
            powers.append(a if a < q else a ^ modulus)
        log = {x: i for i, x in enumerate(powers[:-1])}
        require(len(log) == g and powers[-1] == 1, "field model")
        h = powers[:g:g//m]
        two = {x ^ y for x in h for y in h} - {0}
        three = {x ^ y ^ z for x in h for y in h for z in h} - {0}
        den = {powers[(log[x]-log[y]) % g]: y for x in two for y in two}
        for x in three:
            den.setdefault(x, 1)
        full.add(len(den) == g)
        require(len(den) >= min(g, m*m//2), "grid bound")
        energy = good = largest = moment = 0
        for d in range(q):
            # Character orthogonality sums the fourth powers over all p-1
            # nontrivial characters by counting equal pair sums of logs.
            freq = Counter(log[d ^ x] % p for x in h if x != d)
            pairs = Counter()
            for a in freq:
                for b in freq:
                    pairs[(a+b) % p] += freq[a]*freq[b]
            moment += p*sum(v*v for v in pairs.values())-sum(freq.values())**4
            if d not in den:
                continue
            values = Counter((log[d ^ x]+log[den[d]]+log[y]) % g
                             for x in h if d != x for y in h)
            energy += sum(v*v for v in values.values())+(m if d in h else 0)**2
            good += sum(v for j, v in values.items() if j % p)
            largest = max(largest, sum(1 for j in values if j % p))
        require(moment <= (p-1)*(2*q*m*m+3*(1+isqrt(q))*m**4), "fourth moment")
        require(energy <= len(den)*m*m+m**4 and largest*len(den)*energy >= good**2,
                "collision or distinct output bound")
    require(full == {True, False}, "missing slope case")
    print("Checked character moments and pair collisions in six small examples.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-floor", action="store_true")
    if parser.parse_args().audit_floor:
        with gzip.open(CERT) as stream:
            audit(json.load(stream)["windows"])
    require(GROUP == KNOWN*COFACTOR == FIELD-1 and gcd(KNOWN, COFACTOR) == 1
            and KNOWN == prod(PRIMES) and len(set(PRIMES)) == 4
            and all(fmpz(p).is_prime() for p in PRIMES), "known component")
    require(FLOOR**14 > COFACTOR and N == 1229 and ROOTS == 785535014
            and (P, Q) == (36871, 46703) and min(PRIMES[2:]) > FLOOR, "sieve data")
    require(KNOWN < bound(P) < bound(Q) < GENERAL < PRODUCT < SEROUSSI, "order bounds")
    small_fields()
    multipliers(GENERAL, 1, 1, 2**38, 426)
    multipliers(GENERAL, 128, 3327, 2**26, 423)
    multipliers(PRODUCT, 512, 53187, 2**22, 435)
    multipliers(SEROUSSI, 2048, 850105, 2**18, 440)
    runs(bound(P), P, 696, 681)
    runs(bound(Q), Q, 697, 682)
    runs(GENERAL, None, 714, 697)
    runs(PRODUCT, None, 724, 707)
    runs(SEROUSSI, None, 730, 713)


if __name__ == "__main__":
    main()
