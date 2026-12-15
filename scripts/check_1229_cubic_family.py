"""Verify 268 individual alternatives for the degree-1229 Product cubic.

--log INDEX VALUE checks the proposed logarithm for a one-based partner.
The identities, irreducibility and four known prime tests run by default.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from math import gcd

from check_1229_cubic_partners import (
    D, DATA, G, H, PRIMES, U, X, irreducible, poly, require,
)

CERT = DATA/'degree-1229-cubic-family.json'
MOD = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())[
    'modulus_hex'], 16)
FIELD = poly(MOD)
FLIP = str.maketrans('01', '10')


def representative(v):
    """Least 1229-bit rotation of the word or its complement."""
    word = format(v, '01229b')*2
    best = '1'*1229
    for pattern in ('0'*7, '1'*7):
        start = word.find(pattern)
        while 0 <= start < 1229:
            candidate = word[start:start+1229]
            if pattern[0] == '1':
                candidate = candidate.translate(FLIP)
            best = min(best, candidate)
            start = word.find(pattern, start+1)
    if best[0] == '0':
        return int(best, 2)
    return min((w << i) % G for i in range(1229) for w in (v, G-v))


def check(row):
    m, c, e = row
    t = poly(m)
    require(irreducible(t), 'partner')
    v = t % FIELD
    require(v != 0 and v*D.pow_mod(c, FIELD) % FIELD == X.pow_mod(e, FIELD),
            'field identity')
    require(all(v.pow_mod(G//p, FIELD) != 1 for p in PRIMES), 'known tests')
    return t.degree()


def verify(rows, workers):
    require(FIELD.degree() == 1229 and irreducible(FIELD), 'field')
    require(all(D.pow_mod(G//p, FIELD) != 1 for p in PRIMES), 'cubic tests')
    require(len(rows) == len(set(m for m, _, _ in rows)) == 268 and rows == sorted(rows),
            'distinct masks')
    require(all(0 < v < G and gcd(v, G) == 1 for _, c, e in rows for v in (c, e)),
            'unit coefficients')
    chain = [poly(m) for m, _, _ in rows if m.bit_length()-1 in (6, 30, 150, 750)]
    require(len(chain) == 4 and chain[0] == poly(67), 'sextic')
    for a, b in zip(chain, chain[1:]):
        d = a.degree()
        require(b == sum(H**i*U**(d-i) for i in range(d+1) if a[i]), 'pullback')
    offsets = [0]+[e*pow(c, -1, G) % G for _, c, e in rows]
    exceptions = []
    classes = set()
    for (i, a), (j, b) in combinations(enumerate(offsets), 2):
        v = (b-a) % G
        if gcd(v, G) != 1:
            exceptions.append((i, j, gcd(v, G)))
        classes.add(representative(v))
    require(exceptions == [(112, 218, 36871), (210, 254, 46703)], 'exceptions')
    require(len(classes) == 36046, 'reciprocal classes')
    print('Verified 36046 classes and two exceptions', flush=True)
    with ProcessPoolExecutor(workers) as pool:
        degrees = list(pool.map(check, rows))
    require(min(degrees) == 6 and max(degrees) == 2561, 'degrees')
    print('Verified 268 identities and 1076 prime tests')


def recover(rows, index, value):
    require(1 <= index <= len(rows), 'index')
    m, c, e = rows[index-1]
    require(X.pow_mod(value % G, FIELD) == poly(m) % FIELD, 'partner logarithm')
    result = (e-value)*pow(c, -1, G) % G
    require(X.pow_mod(result, FIELD) == D, 'cubic logarithm')
    print('Cubic logarithm', hex(result))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--log', type=lambda x: int(x, 0), nargs=2)
    args = parser.parse_args()
    rows = [tuple(int(x, 16) for x in row) for row in json.loads(CERT.read_text())]
    if args.log:
        recover(rows, *args.log)
    else:
        verify(rows, args.workers)
