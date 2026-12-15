"""Recover the degree-1229 cofactor given a stripped return and Omega >= 11.

The full search can require millions of lattice reductions. Default tests
exercise both sizes of the factor search on planted inputs.
"""
import argparse
import gzip
import json
from math import comb, gcd, prod
from pathlib import Path

import gmpy2
from flint import fmpz_mat, fmpz_poly, nmod_poly

from check_1229_eleven_return import (
    F, GROUP, KNOWN, N as DEGREE, PRIMES, complete_powers, exact_order,
    factor_classes, irreducible, modulus, prime,
)
from check_1229_return_digits import portions, saturate
from check_1229_stripped_return import (
    C, CERT as PREVIOUS, DATA, H, J, N, STEP, U, Z, check_full, mod,
    require, signed_orders, strip, verify as prior, wheel_primes,
)

CERT = DATA/'degree-1229-eleven-stripped.json.gz'
L = 3112*10**12
BASE = STEP*L
D = 24


def blocks(h):
    """Yield intervals of possible t and guaranteed radii for their centers."""
    n = C//J**(11-h)
    m = D//h-1
    top = int(gmpy2.iroot(n, h)[0])//BASE
    cost = gmpy2.mpz(D)**D*2**(D*(D-1)//2)*gmpy2.mpz(n)**(m*(m+1))
    lo = Z
    while lo <= top:
        hi = min(top, 17*lo//16)
        target = (gmpy2.mpz(BASE*lo)**(2*m*D)-1)//cost
        x = int(gmpy2.iroot(target, D*(D-1))[0])
        require(x > 0 and x**(D*(D-1)) <= target, 'evaluation radius')
        yield lo, hi, x
        lo = hi+1


SHIFT = fmpz_mat([[comb(i, j)*2**(i-j) if j <= i else 0 for j in range(D)]
                  for i in range(D)])


def initial(n, base, m, center, x):
    """Size-reduce the triangular basis before scaling its columns."""
    b = (pow(base, -1, n)+center) % n
    rows = []
    for i in range(D):
        w = min(i, m)
        row = [comb(w, i-j)*b**(i-j)*n**(m-w) if i-w <= j <= i else 0
               for j in range(D)]
        for j in reversed(range(i)):
            z = row[j]//rows[j][j]
            for k in range(j+1):
                row[k] -= z*rows[j][k]
        rows.append(row)
    return fmpz_mat([[c*x**j for j, c in enumerate(row)] for row in rows])


def scan(n, base, m, lo, hi, x):
    """Translate the reduced basis by two scaled units after every miss."""
    matrix = initial(n, base, m, lo+x, x)
    for a in range(lo, hi+1, 2*x):
        reduced, transform = matrix.lll(transform=True)
        v = [int(reduced[0, i]) for i in range(D)]
        require(transform*matrix == reduced and
                0 < D*sum(c*c for c in v) < (base*a)**(2*m), 'short vector')
        f = fmpz_poly([c//x**j for j, c in enumerate(v)])
        for root, _ in f.roots():
            t = a+x+int(root)
            if abs(int(root)) <= x:
                p = 1+base*t
                if 1 < p < n and n % p == 0:
                    return p
        matrix = reduced*SHIFT
    return None


def exceptional(n, base):
    if prime(n):
        return [n]
    h = 2 if n < 2**291 else 3
    if base < BASE or n > C//J**(11-h) or gcd(base, n) != 1:
        return None
    for lo, hi, x in blocks(h):
        p = scan(n, base, D//h-1, lo, hi, x)
        if p:
            left = exceptional(p, base)
            right = exceptional(n//p, base)
            return sorted(left+right) if left and right else None
    return None


def bounds():
    require(N**19 > C and Z**19 > C and H**2 > 4*10**10, 'stripping')
    floor = [J, BASE*Z, STEP*Z**2*4*10**10, STEP*Z**3*4*10**10, STEP*Z**4*4*10**10]
    for counts in [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]:
        require(prod(floor[k] for k in counts)*J**(11-len(counts)) > C,
                'four occurrences')
    require(floor[1] > F and C < J**9*2**291 and floor[1]**3 > 2**291, 'size')
    require(BASE < 2**63 and C//J**9 < floor[1]**3, 'residual')
    for h, expected in [(2, 93392), (3, 4850248)]:
        count = sum((hi-lo)//(2*x)+1 for lo, hi, x in blocks(h))
        require(count == expected, 'interval count')
        print(h, 'factors:', count, 'lattice intervals')


def recover(n, powers, multiplier):
    regular = saturate(n, pow(3, STEP*prod(powers), n)-1)
    ps = factor_classes(regular, powers) if regular > 1 else []
    if ps is None:
        return None
    if regular < n:
        groups, missed = portions(n//regular, powers, multiplier=multiplier)
        if missed != 1:
            return None
        for d, part in groups.items():
            more = exceptional(part, STEP*d)
            if more is None:
                return None
            ps.extend(more)
    require(prod(ps) == n and all(map(prime, ps)), 'prime factorization')
    return sorted(ps)


def controls(extended):
    q = 3112000000000057
    rs = [2226000000000103, 2226000000001447, 2226000000003181]
    base = STEP*q
    ps = [1+base*r for r in rs]
    require(all(map(prime, [q]+rs+ps)), 'planted primes')
    for r, p in zip(rs, ps):
        require(pow(3, base, p) != 1 and pow(3, STEP*r, p) != 1, 'mixed order')
    for sample in [ps, [ps[0]]*2]:
        require(recover(prod(sample), {q: q}, prod(rs)) == sample, 'mixed recovery')
    print('Three distinct primes and a repeated prime recovered')
    if extended:
        for h in (2, 3):
            lo, _, x = list(blocks(h))[-1]
            for offset in (0, 5, 8):
                t = lo+offset*x
                p = 1+BASE*t
                other = C//(J**(11-h)*p)
                while gcd(other, BASE) != 1:
                    other -= 1
                hit = scan(other*p, BASE, D//h-1, lo, lo+8*x, x)
                require(hit and other*p % hit == 0, 'translated root')
        print('Upper-scale endpoints and translated centers verified')


def verify(args):
    y, S = prior(argparse.Namespace(replay=False))
    with gzip.open(PREVIOUS) as stream:
        end = json.load(stream)['w2']['effective'][1]
    with gzip.open(CERT) as stream:
        rows = json.load(stream)

    def check(name, base, lo, hi, last, memory, count):
        row = rows.pop(name)
        result = check_full(row, base, lo, hi, last)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == count, 'window')
        if args.replay:
            require(mod.run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return result

    w = pow(y, C-1, C)
    for i in range(3, 6):
        lo = (112+500*i)*10**12
        end = check(f'd{i}', w, lo, lo+500*10**12, end, 2150, 20)
    check('power19', pow(y, N**19, C), H, 4*10**10, H, 240, 2)
    require(not rows and end >= L and L < H**3 and L//H < 19300000000,
            'reduced orders')
    require(gcd(S, N) == 1 and S*Z*U*L > 2**411, 'period')
    bounds()
    controls(args.extended)
    print('62 unit products verified. Reduced order bound', L)
    return S


def test(time, taps, S):
    s = strip(time, N)
    require(1 <= s <= U**2, 'shortened time outside range')
    require(0 < taps[0] < taps[1] < taps[2] < DEGREE, 'taps')
    f = modulus(DEGREE, taps)
    require(irreducible(f), 'reducible pentanomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, S*time, GROUP)
    g = gcd(C, e-1)
    returned = x.pow_mod(e, f) == x
    require(returned == (x.pow_mod(KNOWN*g, f) == 1), 'field test')
    print('Shortened time', s, 'return', returned, 'gcd', g)
    if returned and g < C:
        print('Nonprimitive by proper gcd.')
    if saturate(C, e-1) != C:
        return
    ps = recover(C, complete_powers(S//STEP, s), N**19)
    if ps is None:
        print('No verified factorization.')
        return
    print('Cofactor primes', ps)
    if returned:
        order = exact_order(x, f, list(PRIMES)+ps)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--time', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    scale = verify(args)
    if args.time is not None:
        test(args.time, args.taps, scale)
