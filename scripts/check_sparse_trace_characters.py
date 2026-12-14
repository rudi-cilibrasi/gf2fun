"""Unconditional finite checks for the character variance and tap estimates.

Check whole residue grids, including nonunits, and all tap cutoffs in both
orientations for normalized irreducible pentanomials through degree 15.
No finite check establishes GRH or the asymptotic estimates.
"""
from fractions import Fraction as F
from math import gcd, log2, prod

from check_sparse_factor_tail import irreducibles


def subgroup(r):
    values = [1]
    while (a := 2*values[-1] % r) != 1:
        values.append(a)
    return values


def variance(r):
    group = subgroup(r)
    n = len(group)
    strata = []
    for q in range(2, r+1):
        if r % q:
            continue
        image = {x % q for x in group}
        u = len(image)
        h = n//u
        units = [x for x in range(1, q) if gcd(x, q) == 1]
        assert h*u == n and h <= r//q
        strata.append((q, image, u, h, units))
    counts = [0]*r
    # Each multiplier contributes to j = x/h when x enters the prefix.
    for x in range(1, r+1):
        for a in group:
            counts[x*a % r] += 1
        mean = F(n*x, r)
        actual = sum((c-mean)**2 for c in counts)
        total = (n*int(x == r)-mean)**2
        for q, image, u, h, units in strata:
            length = x//(r//q)
            hits = [a for a in units if a <= length]
            size = len(hits)
            pairs = sum(a*s % q <= length for a in hits for s in image)
            phi = len(units)
            residual = F(pairs*phi-u*size**2, phi)
            assert residual >= 0
            layer = n*h*residual+phi*(F(n*size, phi)-mean)**2
            assert layer == sum((counts[a*(r//q)]-mean)**2 for a in units)
            total += layer
        assert actual == total


def ranges(support):
    n = support[-1]
    ends = {n}
    for a in support[1:]:
        while a < 4*n:
            if a >= n:
                ends.update([a, a-1])
            a *= 2
    ends.add(4*n)
    return sorted(x for x in ends if n <= x <= 4*n)


def prefixes(support):
    # Direct coefficient recurrence for X f'/f.
    derivative = {x for x in support if x % 2}
    taps = support[1:]
    n = support[-1]
    coef = [0]
    for j in range(1, 4*n+1):
        coef.append((int(j in derivative)+sum(coef[j-e] for e in taps if e <= j)) % 2)
    count = 0
    for x in ranges(support):
        levels = [(x//a).bit_length() for a in taps]
        word = sum(1 << a for a in derivative)
        bound = len(derivative)
        for i in range(levels[0]):
            active = [a << i for a in support if a << i <= x]
            old, word = word, 0
            for shift in active:
                word ^= old << shift
            word &= (1 << (x+1))-1
            bound *= len(active)
        assert word == sum(v << i for i,v in enumerate(coef[:x+1]))
        assert word.bit_count() <= bound
        assert bound == len(derivative)*prod(F(i+1, i)**l for i,l in enumerate(levels, 1))
        count += 1
    return count


def exponents():
    k = log2(5/2)
    for conditional in [False, True]:
        def exponent(s):
            t = s-2 if conditional else (3*s-5)/4
            return 1+2*k*t
        limit = 1.001 if conditional else 1.661
        cutoff = 2.378 if conditional else 2.170
        assert exponent(2) < limit and exponent(cutoff) < 2
        print("GRH" if conditional else "Unconditional", exponent(2), exponent(cutoff))
    assert 3*k/(k+1) < 1.708 and 3*k*1.17/(k+1) < 2


if __name__ == "__main__":
    exponents()
    grids = polys = checks = 0
    for r in range(3, 128, 2):
        variance(r)
        grids += r
    for f in irreducibles(15):
        if f.bit_count() != 5:
            continue
        support = [i for i in range(f.bit_length()) if f & (1 << i)]
        if gcd(*support) == 1:
            polys += 1
            for s in (support, [support[-1]-a for a in reversed(support)]):
                checks += prefixes(s)
    print(grids, "grids,", polys, "pentanomials,", checks, "prefix comparisons.")
