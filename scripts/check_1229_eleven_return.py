"""Factor the degree-1229 cofactor given a short simultaneous return and Omega >= 11.

--extended runs full-size batch tests. --replay regenerates the new ECM products.
"""
import argparse
import gzip
import json
from math import comb, gcd, lcm, prod
from pathlib import Path

from flint import fmpz, fmpz_mat, fmpz_poly, nmod_poly

from check_1229_excess import B as CUT
from check_1229_one_prime import (
    A0, C, DATA, E as PREVIOUS, GROUP, H, J, KNOWN, N, PRIMES, R, STEP, TMAX, U,
    audit, check_full, exact_order, irreducible, modulus, prime, require, run_window,
    signed_orders, wheel_primes,
)
from check_1229_return_digits import portions
from check_1229_short_return import batch

CERT = DATA/'degree-1229-eleven-return.json.gz'
E = 9704252389196530
F = STEP*R[0]*E
W = STEP*CUT**2
B0 = STEP*U
TRIALS = 2**29
CARRIES = 24086


def bounds():
    require(81*10**14 < E < U < CUT**2 and TMAX < E*CUT**2, 'prime alternatives')
    require(U//E == 94 and TMAX//E**2 == 8880 < 227**2 < H, 'small part')
    small = lcm(*range(1, 3843))
    require(all(small % (A0*i) == 0 for i in range(1, 227)), 'obstruction')
    z = gcd((C-1)//STEP, A0*lcm(*range(1, 12426)))
    require(z == 955587 and small % z == 0 and E > R[0], 'common divisor')
    require(2**11*C < W**12 and F**4*J**7 > C, 'easy classes')
    for h in (2, 3):
        require(2**h*C < F**(h+1)*J**(11-h), 'large class coefficients')
    caps = {h: C//(F*B0**h*J**(10-h)) for h in range(2, 11)}
    require(all(caps[h] < TRIALS**h for h in range(4, 11)), 'batch limit')
    require(3*caps[3] < B0*TRIALS**2 and 3*caps[3]//(B0*TRIALS) == CARRIES,
            'cubic coefficients')
    require(2*caps[2] < B0*2**42 and C < F*J**8*2**254, 'two factors')
    require(B0 > 2**70 and 2**254 < (B0*2**42)**3, 'small group')
    for j in range(1, 43):
        # Raise the LLL and evaluation bound to the twelfth power.
        require(12**6*2**(33+254*15+66*j) < 2**(60*(69+j)), 'lattice bound')


def verify(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    require(len(rows) == 6, 'window count')
    end = PREVIOUS
    for i, row in enumerate(rows):
        lo = (6690+500*i)*10**12
        hi = lo+500*10**12
        end = check_full(row, y, lo, hi, end)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == 20, 'wheel')
        if args.replay:
            require(run_window(args, f'd{i}', lo, hi, y, 2150) == row, 'replay')
    A = signed_orders()
    require(end == E and gcd(pow(y, C-1, C)-1, C) == 1 and A == A0*prod(R),
            'projected orders')
    require(STEP*A*E > 2**302, "survivor period")
    bounds()
    print('120 unit products through', E, 'and all size inequalities verified')
    return A


def linear_factor(n, base, j):
    """Look for a factor 1+base*t with 2^(j-1) <= t <= 2^j."""
    x = 1 << j
    b = pow(base, -1, n)
    rows = [[comb(i, r)*b**(i-r)*n**max(5-i, 0)*x**r if r <= i else 0
             for r in range(12)] for i in range(12)]
    original = fmpz_mat(rows)
    reduced, transform = original.lll(gram='exact', transform=True)
    require(transform*original == reduced, 'lattice membership')
    v = [int(reduced[0, r]) for r in range(12)]
    require(0 < 12*sum(c*c for c in v) < (base*(x//2))**10, 'short vector')
    f = fmpz_poly([c//x**r for r, c in enumerate(v)])
    for root, _ in f.roots():
        t = int(root)
        if 0 < t <= x:
            p = 1+base*t
            if p < n and n % p == 0:
                return p
    return None


def evaluate(n, base, coeffs):
    if coeffs[-1] <= 0:
        return None
    _, factors = fmpz_poly(coeffs).factor()
    if not all(f.degree() == 1 for f, _ in factors):
        return None
    ps = [int(f(base)) for f, e in factors for _ in range(e)]
    return sorted(ps) if prod(ps) == n and all(map(prime, ps)) else None


def cubic(n, base):
    top, digit = divmod(n//base**2, base)
    for carry in range(min(top, CARRIES+1)):
        ps = evaluate(n, base, [1, n//base % base, digit+carry*base, top-carry])
        if ps:
            return ps
    return None


def split(n, base):
    if prime(n):
        return [n]
    require(n > base and n % base == 1 and base > B0, 'group shape')
    digits = []
    k = n
    while k:
        k, digit = divmod(k, base)
        digits.append(digit)
    ps = evaluate(n, base, digits)
    if ps:
        return ps
    if n < 2**254:
        ps = evaluate(n, base, [1, digits[1], n//base**2])
        if ps:
            return ps
        for j in range(42, 0, -1):
            divisor = linear_factor(n, base, j)
            if divisor:
                break
        else:
            return None
    else:
        divisor = batch(n, 1+base, base, TRIALS)
        if not divisor:
            return cubic(n, base)
    left = split(divisor, base)
    right = split(n//divisor, base)
    return sorted(left+right) if left and right else None


def factor_classes(n, powers):
    groups, residual = portions(n, powers)
    require(residual == 1, 'missing local order')
    result = []
    for d, part in groups.items():
        ps = split(part, STEP*d)
        if not ps:
            return None
        result.extend(ps)
    require(prod(result) == n and all(map(prime, result)), 'prime reconstruction')
    return sorted(result)


def complete_powers(A, s):
    qs = {2, 3, 5, 7, 19, 227, 1987, *R}
    qs.update(int(p) for p, _ in fmpz(s).factor())
    m = A*s
    powers = {}
    for q in qs:
        require(prime(q), 'unproved prime')
        z = 1
        while m % q == 0:
            z *= q
            m //= q
        if z > 1:
            powers[z] = q
    require(m == 1 and prod(powers) == A*s, 'time factorization')
    return powers


def controls(A, extended):
    q = 914514523901155409
    base = STEP*q
    ps = [1+3*base]*6+[1+5*base]*5
    require(factor_classes(prod(ps), complete_powers(A, q)) == ps, 'digit control')
    pair = [1+base*t for t in (1099511627813, 2247876699749039995346)]
    n = prod(pair)
    require(n.bit_length() == 253 and linear_factor(n, base, 41) == pair[0]
            and split(n, base) == pair, 'lattice control')
    triple = [1+base*t for t in (137438953496, 137438954525, 137438955488)]
    require(cubic(prod(triple), base) == triple, 'cubic carry')
    print('Repeated factors, 253-bit lattice example and cubic carry verified')
    if extended:
        # Plant divisors at both endpoints and the midpoint of every scale.
        for j in range(1, 43):
            x = 1 << j
            for t in (x//2, 3*x//4, x):
                divisor = 1+base*t
                cofactor = (2**254-1)//divisor
                while gcd(base, cofactor) != 1:
                    cofactor -= 1
                sample = divisor*cofactor
                hit = linear_factor(sample, base, j)
                require(hit and 1 < hit < sample and sample % hit == 0, 'lattice scale')
        print('All 42 lattice scales verified')
        four = [1+base*t for t in (134217741, 134218764, 134219754, 134220749)]
        for sample in (triple, four):
            require(split(prod(sample), base) == sample, 'batch control')
        print('Full batch controls verified')


def test(s, taps, A):
    require(1 <= s <= TMAX and 0 < taps[0] < taps[1] < taps[2] < N, 'input')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible pentanomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, STEP*A*s, GROUP)
    g = gcd(C, e-1)
    returned = x.pow_mod(e, f) == x
    require(returned == (x.pow_mod(KNOWN*g, f) == 1), 'return equivalence')
    print('Return at S*s:', returned, 'gcd:', g)
    if g != C:
        if returned:
            print('Nonprimitive by proper gcd.')
        return
    ps = factor_classes(C, complete_powers(A, s))
    if ps is None:
        print('No complete factorization. The eleven-factor guarantee does not apply.')
        return
    print('Prime factors of C:', ps)
    if returned:
        order = exact_order(x, f, list(PRIMES)+ps)
        print('Exact root order:', order, 'primitive:', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(maxmem=None, transcripts=None)
    parser.add_argument('--multiple', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    A = verify(args)
    controls(A, args.extended)
    if args.multiple is not None:
        test(args.multiple, args.taps, A)
