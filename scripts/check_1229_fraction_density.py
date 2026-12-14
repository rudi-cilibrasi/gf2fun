"""Exact counts and upper bounds on failed prime tests in the q=1024 model.

Use --energy to repeat the cyclic convolutions. Use --derivative to
regenerate the separation product. The full logarithms have their own
direct power verifier in check_1229_complete_factor_base_logs.py.
"""
import argparse
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial, gcd

from flint import fmpz_mod_poly_ctx, nmod_poly

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_floor_70 import FLOOR
from check_degree_1229 import PRIMES, COFACTOR, GROUP

N = 52377
MOD = GROUP//(PRIMES[0]*PRIMES[1])
ENERGIES = (204121668409183, 161150851419937, 10771449838003, 10771510575625)
DERIVATIVE = int(
    "625678914934574472421385880129503813759663534681881950089732805635807239"
    "557207691175184682854519206627773511813953647754741078452657538594903575"
    "828302421641258013639725599859020289218155927641147979226048029325882707"
    "650126596210832826164211205664574008959301056271639536679245414455261406"
    "599113840384753002216025933763042302919428995923454370164449515421802155"
)


def require(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def derivative(xs):
    ring = fmpz_mod_poly_ctx(MOD)
    level = [ring([-v, 1]) for v in xs]
    while len(level) > 1:
        level = [a*b for a, b in zip(level[::2], level[1::2])] + level[2*(len(level)//2):]
    value = 1
    for t in level[0].derivative().multipoint_evaluate(xs):
        value = value*int(t) % MOD
    return value


def energy(xs, p):
    m = min(p, 2**21)
    bins = [0]*m
    for x in xs:
        bins[(x % p)*m//p] += 1
    # Each ordinary convolution coefficient is at most N^2.
    require(N**2 < 2**32-5, 'convolution modulus')
    a = nmod_poly(bins, 2**32-5)
    b = a*a
    counts = [int(b[i])+int(b[i+m]) for i in range(m)]
    require(sum(counts) == N**2, 'missing pairs')
    total = sum(c*c for c in counts)
    if m != p:
        total += 2*sum(c*counts[i-1] for i, c in enumerate(counts))
    return total


def distribution(h):
    # Count coprime pairs on the smaller factor degrees by inclusion-exclusion.
    ways = [1]+[0]*h
    mu = ways.copy()
    for d, m in [(1, 2), (2, 1), (4, 3), (5, 6), (10, 99)]:
        for j in range(h, 0, -1):
            ways[j] += sum(comb(m+t-1, t)*ways[j-t*d] for t in range(1, j//d+1))
            mu[j] += sum((-1)**t*comb(m, t)*mu[j-t*d] for t in range(1, min(m, j//d)+1))
    sums = list(accumulate(ways))
    caps = range(h, -1, -20)
    small = [[sum(mu[t]*sums[i-t]*sums[j-t] for t in range(min(i, j)+1))
              for j in caps] for i in caps]

    def parts(i, a):
        return int(i == 0) if not a else comb(i-1, a-1)

    d = h//20
    out = [0]*(2*d+1)
    for a in range(d+1):
        for b in range(d+1):
            out[a+b] += comb(N, a)*comb(N-a, b)*sum(
                small[i][j]*parts(i, a)*parts(j, b)
                for i in range(a, d+1) for j in range(b, d+1))
    return out


def peak(k):
    j = k*(N-1)//2
    return sum((-1)**i*comb(k, i)*comb(j-i*N+k-1, k-1) for i in range(j//N+1))


def density(h):
    counts = distribution(h)
    total = sum(counts)
    known = Fraction(sum(counts[:4]))
    missing = Fraction(0)
    for k, count in enumerate(counts[4:], 4):
        # Freeze k-4 assignments for each known-prime test.
        known += Fraction(count*sum(ENERGIES), comb(N-k+4, 4)*24)
        missing += Fraction(count*13*peak(k), comb(N, k)*factorial(k))
    require(2*h < 1229 and 2*len(counts)*N < FLOOR and 0 < total-known and
            (known+missing)*10000 < total and missing*20000 < total-known,
            'density bounds')
    print(h, total.bit_length()-1, float(known/total), float(missing/total))
    return total-known-missing


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--energy', action='store_true')
    parser.add_argument('--derivative', action='store_true')
    args = parser.parse_args()
    logs = full_logarithms()
    xs = [v for p, v in logs.items() if p.bit_length() == 21]
    require(len(xs) == N and gcd(DERIVATIVE, MOD) == 1 and
            (FLOOR+1)**14 > COFACTOR, 'separation or prime bound')
    if args.energy:
        require(tuple(energy(xs, p) for p in PRIMES) == ENERGIES, 'energy mismatch')
    if args.derivative:
        require(derivative(xs) == DERIVATIVE, 'derivative mismatch')
    for h, bits in ((600, 737), (605, 743), (614, 752)):
        require(density(h) > 2**bits, 'primitive count')
