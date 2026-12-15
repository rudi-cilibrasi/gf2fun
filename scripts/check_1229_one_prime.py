"""Degree-1229 recovery with one proposed prime, or one normalized cubing return."""
import argparse
import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path

from flint import fmpz, fmpz_poly, nmod_poly

from check_1229_excess import E as PREVIOUS
from check_1229_order_358966 import BOUND, DATA, V, check_full, run_window, wheel_primes
from check_1229_return_digits import LIMIT, recover, saturate, supplied
from check_1229_short_return import (
    C, GROUP, H, J, KNOWN, N, PRIMES, R, STEP, U, audit, exact_order, irreducible,
    modulus, prime, require, signed_orders,
)

CERT = DATA/'degree-1229-one-prime.json.gz'
E = 6704252486046280
D = 81*10**14
F = STEP*R[0]*E
QMAX = 26498369388514532092
TMAX = U**2
A0 = 16*3*5*7*19*227*1987


def residue_bounds():
    """Lower bounds for products of distinct multipliers, grouped by q mod 60."""
    minima = {}
    for q in range(1, 60):
        if gcd(q, 60) != 1:
            continue
        ts = []
        for t in range(1, 200):
            p = 1+STEP*q*t
            if p % 8 in (1, 7) and gcd(p, 15) == 1:
                ts.append(t)
        require(len(ts) >= 11, 'multiplier list')
        minima[q] = prod(ts[:10]), prod(ts[:11])
    require(min(v[1] for v in minima.values()) == 3138418483200, 'unrestricted')
    require(F*(STEP*V)**11*3138418483200 > C, 'prefix applies')
    subset = [v for q, v in minima.items() if q % 15 in (8, 11, 13, 14)]
    ten, eleven = [min(v[i] for v in subset) for i in range(2)]
    require((ten, eleven) == (203283924480, 8131356979200), 'prefix minima')
    require(F*(STEP*2*U)**11*eleven > C, 'distinct q bound')
    require(C//(F*(STEP*U)**11*eleven) == 1486 and R[1] > 1486*R[0],
            'large multiplier')
    require((STEP*U)**11*eleven*2**120 > C and F*(STEP*U)**10*ten*2**87 > C,
            'distinct size bounds')


def verify(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    require(len(rows) == 2, 'window count')
    end = PREVIOUS
    for i, row in enumerate(rows, 6):
        lo = (2690+500*i)*10**12
        hi = lo+500*10**12
        end = check_full(row, y, lo, hi, end)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == 20, 'wheel')
        if args.replay:
            require(run_window(args, f'd{i}', lo, hi, y, 2150) == row, 'replay')
    A = signed_orders()
    require(A == A0*prod(R) and end == E and gcd(pow(y, C-1, C)-1, C) == 1,
            'local orders')
    require((1+STEP*BOUND**2)**12 > C and 1+STEP*BOUND**2 < F, 'least prime')
    require(BOUND**2//E <= 307395 and 2**76//(STEP*D) <= 3842, 'small prime')
    require(E > 307395 and U < BOUND**2 and H < E, 'small quotients')
    require(F*2**(76*11) > C and F*J**12 > C and F**2*J**10 > C, 'large prime')
    require(STEP*E**2 > F, 'mixed orders')
    upper = TMAX//E**2
    require(upper == 18607 < 227**2 and upper < H, 'residual factor')
    small = lcm(*range(1, 3843))
    require(all(small % (A0*i) == 0 for i in range(1, 227)), 'first obstruction')
    z = gcd((C-1)//STEP, A0*lcm(*range(1, upper+1)))
    require((C-1) % STEP == 0 and z == 955587 and small % z == 0,
            'common prime power')
    require(U//E == 136 and F*(STEP*QMAX)**11 <= C < F*(STEP*(QMAX+1))**11,
            'prime range')
    require(QMAX < 2**65 and 2**11*C < F*(STEP*U)**12, 'digit bound')
    require(C//(F*J**11) == 82557666934 < R[2]//R[0], 'exceptional prime')
    require((STEP*A*TMAX)**1000 > 2**368434, 'period bound')
    residue_bounds()
    print('40 products through', end, 'and one-prime bounds verified')
    return y, A


def from_prime(n, y, q):
    """Return the eleven factors and the exceptional prime, or None."""
    require(U < q <= QMAX and prime(q), 'prime outside candidate range')
    part = saturate(n, pow(y, q, n)-1)
    if part == 1 or not prime(n//part):
        return None
    base = STEP*q
    coeffs = []
    k = part
    while k:
        k, digit = divmod(k, base)
        coeffs.append(digit)
    if len(coeffs) != 12 or coeffs[0] != 1:
        return None
    _, factors = fmpz_poly(coeffs).factor()
    if not all(poly.degree() == 1 for poly, _ in factors):
        return None
    ps = [int(poly(base)) for poly, e in factors for _ in range(e)]
    if len(ps) != 11 or prod(ps) != part or not all(map(prime, ps)):
        return None
    return sorted(ps)+[n//part]


def candidate(s):
    """Extract the only possible q in the simultaneous case."""
    while (z := gcd(s, lcm(*range(1, 137)))) != 1:
        s //= z
    factors = sorted(int(p) for p, k in fmpz(s).factor() for _ in range(k))
    if (len(factors) == 2 and E < factors[0] < U < factors[1] <= QMAX
            and prod(factors) == s and all(map(prime, factors))):
        return factors[1]
    return None


def controls(A):
    # Synthetic prime classes. Squaring and higher powers test saturation.
    q = 914514523901155409
    r = 6704252486046299
    ps = [1+3*STEP*q]*6+[1+5*STEP*q]*5+[1+STEP*R[0]*r]
    n = prod(ps)
    y = pow(3, STEP*A, n)
    require(all(map(prime, ps)) and prime(r) and prime(q), 'planted primes')
    for p, order in zip(ps, [q]*11+[r], strict=True):
        require(y % p != 1 and pow(y, order, p) == 1, 'planted orders')
    require(136*q*r <= TMAX and candidate(136*q*r) == q, 'time control')
    for k in range(12):
        sample = [ps[0]]*k+[ps[6]]*(11-k)+[ps[-1]]
        modulus_sample = prod(sample)
        base = pow(3, STEP*A, modulus_sample)
        require(from_prime(modulus_sample, base, q) == sample, 'digit recovery')
        require(from_prime(modulus_sample, base, 3000000000000011677) is None,
                'wrong shared prime')
    require(candidate(U**2) is None and from_prime(n, 1, q) is None, 'negative tests')
    print('Synthetic order classes and repeated primes verified')


def test(s, taps, y, A):
    require(1 <= s <= TMAX and 0 < taps[0] < taps[1] < taps[2] < N, 'input')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible polynomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, STEP*A*s, GROUP)
    g = gcd(C, e-1)
    returned = x.pow_mod(e, f) == x
    require(returned == (x.pow_mod(KNOWN*g, f) == 1), 'field test')
    print('Return at S*s:', returned, 'gcd:', g)
    if g == C:
        q = candidate(s)
        ps = from_prime(C, y, q) if q else None
        if ps is None:
            print('The simultaneous time implies Omega(C) < 12.')
            return
    elif g == 1:
        require(not returned, 'known part only')
        return
    else:
        if returned:
            print('Nonprimitive by proper gcd.')
        qs = {int(p) for p, _ in fmpz(s).factor() if H < p <= LIMIT}
        qs.update(p for p in R if p <= LIMIT)
        ps = recover(g, supplied(A*s, qs))
        if ps is None:
            print('Order recovery inconclusive.')
            return
    require(prod(ps) == g and all(map(prime, ps)), 'factor verification')
    print('Recovered primes:', ps)
    if returned:
        order = exact_order(x, f, list(PRIMES)+ps)
        print('Exact root order:', order, 'primitive:', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(maxmem=None, transcripts=None)
    parser.add_argument('--multiple', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.add_argument('--prime', type=int)
    args = parser.parse_args()
    y, A = verify(args)
    controls(A)
    if args.prime is not None:
        print('One-prime recovery:', from_prime(C, y, args.prime))
    if args.multiple is not None:
        test(args.multiple, args.taps, y, A)
