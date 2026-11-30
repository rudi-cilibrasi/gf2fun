"""Check common primitive outer polynomials and a prescribed-norm pair in degree 2040.

Requires python-flint (tested with 0.9.0). --census enumerates all binary
outer polynomials at degrees 4, 8 and 12 for the two relative degrees 5, 17.
"""
import argparse
from functools import cache
from itertools import count
from math import isqrt, lcm

from flint import fmpz, fmpz_mod_poly_ctx

RING = fmpz_mod_poly_ctx(2)
X = RING.gen()
PRIMES = {
    4: (3, 5),
    8: (3, 5, 17),
    12: (3, 5, 7, 13),
    20: (3, 5, 11, 31, 41),
    24: (3, 5, 7, 13, 17, 241),
    40: (3, 5, 11, 17, 31, 41, 61681),
    60: (3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321),
    68: (3, 5, 137, 953, 26317, 43691, 131071),
    136: (3, 5, 17, 137, 953, 26317, 43691, 131071, 354689, 2879347902817),
    204: (3, 5, 7, 13, 103, 137, 307, 409, 953, 2143, 2857, 3061, 6529,
          11119, 13669, 26317, 43691, 131071, 1326700741),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def build(mask):
    return RING([(mask >> i) & 1 for i in range(mask.bit_length())])


@cache
def order_primes(n):
    remaining = (1 << n)-1
    for p in PRIMES[n]:
        require(fmpz(p).is_prime() and remaining % p == 0, 'invalid prime factor')
        while remaining % p == 0:
            remaining //= p
    require(remaining == 1, 'incomplete order factorization')
    return PRIMES[n]


def primitive(f):
    if not f.is_irreducible():
        return False
    n = f.degree()
    return all(X.pow_mod(((1 << n)-1)//p,f) != 1 for p in order_primes(n))


def check_examples():
    for mask, expected in [(0x14d, {3:11, 5:13, 17:13}), (0x1107, {5:11, 17:11})]:
        outer = build(mask)
        require(primitive(outer),'outer polynomial is not primitive')
        for d, weight in expected.items():
            f = outer(X**d+X)
            translated = f(X+1)
            require(translated == outer(X**d+X**(d-1)) and primitive(f) and primitive(translated),
                    'incorrect primitive pair')
            require(sum(int(c) for c in f) == weight,'incorrect binary weight')
            print(f'outer {mask:#x}, relative degree {d}, binary degree {f.degree()}, weight {weight}, '
                  f'translated weight {sum(int(c) for c in translated)}')


def check_census():
    for k, expected in [(4,(0,None)), (8,(1,13)), (12,(24,11))]:
        weights = []
        for mask in range((1 << k)+1,1 << (k+1),2):
            if mask.bit_count() % 2 == 0:
                continue
            outer = build(mask)
            if not primitive(outer):
                continue
            first, second = outer(X**5+X), outer(X**17+X)
            if primitive(first) and primitive(second):
                weights.append(max(sum(int(c) for c in f) for f in (first,second)))
        actual = len(weights),min(weights,default=None)
        require(actual == expected,'incorrect exhaustive common-seed results')
        print(f'degree {k}: common outers {actual[0]}, least maximum weight {actual[1]}')


def norm_count():
    n = 2040
    Q = 1 << n
    L = lcm(*((1 << d)-1 for d in (24,40,136)))
    require(L.bit_length() == 185 and (Q-1)%L == 0,'incorrect norm modulus')
    product, primes = 1, 0
    for p in count(3,2):
        if not fmpz(p).is_prime() or L%p == 0:
            continue
        product *= p
        if product > Q-1:
            break
        primes += 1
    lower = (Q-2)//(L**2*(primes+1)**2) - 4**primes*isqrt(Q)
    require(primes == 225 and lower > 1 << 1656,'incorrect Jacobi-sum count')
    print('Each compatible degree-24, 40 and 136 root triple gives more than 2^1656 '
          'values y with y and y+1 primitive and with the two prescribed sets of norms in degree 2040.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census',action='store_true')
    args = parser.parse_args()
    check_examples()
    norm_count()
    if args.census:
        check_census()
