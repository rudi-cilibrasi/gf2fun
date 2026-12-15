"""Factor the degree-1229 cofactor from a short return after stripping N.

--time takes the original normalized time. --prime needs only the large
prime of the shortened time. --replay repeats the seven new ECM windows.
"""
import argparse
import gzip
import json
from math import gcd, prod
from pathlib import Path

import gmpy2
from flint import fmpz, nmod_poly

import check_1229_semismooth as mod
from check_1229_eleven_return import (
    GROUP, N as DEGREE, PRIMES, R, evaluate, exact_order, irreducible,
    linear_factor, modulus, prime,
)
from check_1229_one_prime import V, residue_bounds
from check_1229_return_digits import saturate
from check_1229_return_overlap import (
    B, C, CERT as PREVIOUS, DATA, E, H, J, N, STEP, T, U, W, check_full,
    require, signed_orders, verify as prior, wheel_primes,
)

CERT = DATA/'degree-1229-stripped-return.json.gz'
D = 2**109
Z = 2*1113*10**12+1
LOW = 1612*10**12
BASE = STEP*U


def strip(s, n):
    require(s > 0 and n > 0, 'positive integers required')
    while (d := gcd(s, n)) > 1:
        s //= d
    return s


def candidate(s):
    require(1 <= s <= U**2, 'shortened time outside range')
    for p, _ in fmpz(s).factor():
        if p > U:
            return int(p)
    return None


def reconstruct(n, y, q):
    if not (U < q < 2**65 and prime(q)):
        return None
    g = saturate(n, pow(y, q, n)-1)
    if g in (1, n):
        return None
    base = STEP*q
    coeffs = []
    value = g
    while value:
        value, digit = divmod(value, base)
        coeffs.append(digit)
    if len(coeffs) not in (11, 12) or coeffs[0] != 1:
        return None
    ps = evaluate(g, base, coeffs)
    if ps is None or len(ps) != len(coeffs)-1:
        return None
    rest = n//g
    if len(ps) == 11:
        ps.append(rest)
    else:
        if rest >= 2**218 or gcd(rest, base) != 1:
            return None
        for j in range(24, 39):
            factor = linear_factor(rest, base, j)
            if factor is not None:
                ps.extend([factor, rest//factor])
                break
    if len(ps) == 12 and prod(ps) == n and all(map(prime, ps)):
        return sorted(ps)
    return None


def controls(S):
    q = 914514523901155409
    r = 316912650057057350374175807419
    large = 1+STEP*r
    require(prime(q) and prime(r) and prime(large) and large > D, 'planted primes')
    for t in [1, 16777601, 8589934823, 137438954063]:
        ps = [1+3*STEP*q]*6+[1+5*STEP*q]*(4 if t > 1 else 5)+[large]
        if t > 1:
            ps.append(1+STEP*q*t)
        n = prod(ps)
        y = pow(3, S, n)
        require(all(map(prime, ps)) and q*t <= U**2, 'control size')
        require(saturate(n, pow(y, q*t*r, n)-1) == n and
                saturate(n, pow(y, q*t, n)-1) == n//large, 'control coverage')
        if t > 1:
            require(pow(y, q, ps[-1]) != 1 and pow(y, t, ps[-1]) != 1, 'mixed order')
        s = strip(q*t*r**5, r)
        require(s == q*t and candidate(s) == q, 'shortening')
        require(reconstruct(n, y, q) == sorted(ps), 'planted factorization')
    require(candidate(U**2) is None and reconstruct(n, 1, q) is None, 'negative tests')
    print('Repeated primes and mixed orders verified through scale 38')


def bounds(S):
    F = STEP*R[0]*9704252389196530
    require(STEP*Z*LOW > D and F > D and (STEP*B**2)**12 > C, 'large prime')
    require(D**2*J**10 > C and D*J**12 > C and D*2**(76*11) > C, 'uniqueness')
    require(2**76 < STEP*B**2 and 2**76//(STEP*E) < 3842, 'smallest prime')
    require(D*(STEP*2**65)**11 > C and D*J**9*(BASE*H)**2 > C, 'mixed count')
    for k in (10, 11):
        require(2**k*C < D*J**(11-k)*BASE**(k+1), 'digits')
    require(C < J**10*2**218 and C < D*J**10*BASE*2**38, 'residual')
    require(BASE > 2**70 and 2**23 < H, 'scale range')
    for j in range(24, 39):
        require(12**6*2**(33+218*15+66*j) < 2**(60*(69+j)), 'lattice')
    require(S*Z*U*LOW > 2**410 and E > LOW and Z*T > 10**43, 'period')
    require(STEP*Z**3*J**11 > C and gcd(N, S) == 1, 'prime powers')


def verify(args):
    y = prior(argparse.Namespace(replay=False))
    with gzip.open(PREVIOUS) as stream:
        previous = json.load(stream)['cm']
    with gzip.open(CERT) as stream:
        rows = json.load(stream)

    def check(name, base, lo, hi, last, memory):
        row = rows.pop(name)
        end = check_full(row, base, lo, hi, last)
        require(max(wheel_primes(row['wheel'])) < H, 'wheel prime')
        if args.replay:
            require(mod.run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return end

    count = sum(row['count'] for row in rows.values())
    w = pow(y, C-1, C)
    end = 112850488548630
    for i in range(3):
        lo = (112+500*i)*10**12
        end = check(f'w{i}', w, lo, lo+500*10**12, end, 2150)
    require(end >= LOW and mod.COFACTOR == C, 'projected coverage')
    check('square', pow(y, N**2, C), H, 40000000000, H, 240)
    require(C//(STEP*Z**2*J**11) == 4043876317 < 40000000000 < H**2, 'totient')
    z = int(previous['base'])
    try:
        mod.COFACTOR = N
        end = previous['effective'][1]
        for i in range(2):
            lo = (113+500*i)*10**12
            end = check(f'n{i}', z, lo, lo+500*10**12, end, 2150)
        require(end >= (Z-1)//2, 'predecessor coverage')
        v = int(gmpy2.powmod(z, 12*gmpy2.primorial(34000000), N))
        check('small', v, H, 112000000, H, 120)
    finally:
        mod.COFACTOR = C
    cap = (Z-1)//2
    require(not rows and 34000000**2 > cap and H*112000000 > cap, 'two primes')
    require(cap < 12*H**2, 'large prime powers')
    for ell in (2, 3, 5, 7, 11):
        power = ell
        while power*ell <= H**2:
            power *= ell
        excess = 1
        while power*excess*ell <= cap:
            excess *= ell
        require(12*ell % excess == 0, 'small prime power')
    S = STEP*signed_orders()
    bounds(S)
    controls(S)
    residue_bounds()
    require(D*(STEP*V)**11*3138418483200 > C, 'residue restriction')
    require(D*BASE**11*203283924480*H > C, 'no mixed occurrence')
    cap = C//(BASE**11*8131356979200)
    require(cap < 2**120 and cap//(STEP*Z) < H*W, 'prime residual')
    require(cap//(STEP*Z*LOW) == 100 and cap//(STEP*LOW) == 223808552243099002,
            'overlap multiplier')
    require(gcd(pow(y, N**2, C)-1, C) == 1, 'square of predecessor')
    print(count, 'new unit products. Predecessor bound', Z, 'reduced order above', LOW)
    return y, S


def test(time, taps, y, S):
    s = strip(time, N)
    require(s <= U**2, 'time still too large after removing N primes')
    require(0 < taps[0] < taps[1] < taps[2] < DEGREE, 'taps')
    f = modulus(DEGREE, taps)
    require(irreducible(f), 'reducible polynomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, S*time, GROUP)
    returned = x.pow_mod(e, f) == x
    g = gcd(C, e-1)
    print('Shortened time', s, 'return', returned, 'gcd', g)
    if saturate(C, e-1) == C:
        q = candidate(s)
        ps = reconstruct(C, y, q) if q else None
        if ps is None:
            print('The simultaneous congruence implies Omega(C) < 12.')
            return
        print('Cofactor primes', ps)
    elif returned:
        from check_1229_return_digits import LIMIT, recover, supplied
        qs = {int(p) for p, _ in fmpz(s).factor() if H < p <= LIMIT}
        qs.update(p for p in R if p <= LIMIT)
        ps = recover(g, supplied((S//STEP)*s, qs))
        if ps is None:
            print('Nonprimitive. Exact order recovery failed.')
            return
    else:
        return
    if returned:
        order = exact_order(x, f, list(PRIMES)+ps)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--time', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.add_argument('--prime', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    base, scale = verify(args)
    if args.prime is not None:
        print('One-prime recovery:', reconstruct(C, base, args.prime))
    if args.time is not None:
        test(args.time, args.taps, base, scale)
