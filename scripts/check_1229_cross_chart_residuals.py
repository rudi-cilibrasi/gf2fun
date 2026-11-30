"""Verify actual Seroussi cross-chart products and two one-place reductions of log_g(W0).

Compile the adjacent C++ source with -O3 -std=c++17 -lntl -lgmp. The optional
--rational replay checks both the planted and exhaustive two-exponent searches.
"""
import argparse
import gzip
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from check_1229_complete_factor_base_logs import full_logarithms
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(stem):
    path = DATA / ('degree-1229-' + stem)
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix == '.gz' else path.read_bytes())


def anchor_places(field, anchor):
    record = read('cross-chart-anchor.json')
    pure, corrected = record['pure'], record['corrected']
    x = polynomial(2)
    p, q = [polynomial(int(row['mask'], 16)) for row in (pure, corrected)]
    require((p.degree(), q.degree()) == (1220, 1200) and irreducible(p) and irreducible(q),
            'incorrect native primes')
    a, j, k = pure['exponent'], pure['frobenius'], corrected['frobenius']
    require((a, j, k) == (721, 66, 30) and gcd(a, GROUP) == 1 and pow(anchor, a << j, field) == p,
            'incorrect pure anchor power')
    logs = full_logarithms()
    factors = corrected['scalar_factors']
    require(factors == [[2,-8],[3,-1],[7,1],[61,-2],[1836119,-1]], 'incorrect native scalar factors')
    e = sum(m*logs[mask] for mask, m in factors) % GROUP
    s = pow(x, e, field)
    top, bottom = polynomial(1), polynomial(1)
    for mask, m in factors:
        if m>0:
            top *= polynomial(mask)**m
        else:
            bottom *= polynomial(mask)**(-m)
    require(e == int(corrected['scalar_exponent'], 16) and gcd(e, GROUP) == 1 and
            s*bottom % field == top and pow(anchor, 1 << k, field) == s*q % field,
            'incorrect one-place calibrated anchor equation')
    lift = a << (j-k)
    require(p == pow(x, (lift*e)%GROUP, field)*pow(q, lift, field) % field,
            'incorrect native two-place quotient')
    print('Verified native relative-degree-60 and degree-61 one-place anchor equations.', flush=True)


def cross(backend, field, root):
    rows = read('native-sparse-targets.json.gz')['roots']['seroussi']['places']
    height = read('seroussi-cubic-orders.json')
    require(len(rows) == 119 and len(height) == 7, 'wrong root families')
    b = [int(row['exp'],16)*pow(2,-row['j'],GROUP) % GROUP for row in rows]
    d, points = [], []
    for row in height.values():
        n = (10 << 643) * (row['odd'] << row['k'])
        require(gcd(n,GROUP) == 1, 'nonunit root exponent')
        d.append(int(row['cofactor_log'])*pow(n,-1,COFACTOR) % COFACTOR)
        points.append(pow(polynomial(int(row['coordinate'],16)), pow(n,-1,GROUP), field))
    require(all(gcd(e,COFACTOR)==1 for e in b+d), 'nonunit projected multiplier')
    slopes = [pow(e*pow(f,-1,COFACTOR), 2458, COFACTOR) for e in b for f in d]
    differences = 1
    for i, s in enumerate(slopes):
        for t in slopes[:i]:
            differences = differences*(s-t) % COFACTOR
    require(len(slopes)==833 and gcd(differences,COFACTOR)==1, 'signed slope classes collide')
    values = [mask_of(field), root, *PRIMES, *b, *(mask_of(v) for v in points)]
    subprocess.run([backend.resolve()], input='\n'.join(map(str, values))+'\n', text=True, check=True)
    print('The 833 signed slope classes are disjoint modulo every prime divisor of the cofactor.', flush=True)


def lattice(residue, modulus):
    u, v = (1, residue), (0, modulus)
    while True:
        nu = sum(t*t for t in u)
        if sum(t*t for t in v)<nu:
            u, v = v, u
            continue
        q = (2*sum(a*b for a, b in zip(u,v)) + nu)//(2*nu)
        if q == 0:
            return (*u, *v)
        v = tuple(y-q*x for x,y in zip(u,v))


def reconstruction(backend, field, anchor, exponent):
    modulus = prod(PRIMES[:3])
    planted = 401*pow(307,-1,GROUP) % GROUP
    for rows, z, e in [(1, pow(polynomial(2),planted,field), planted), (1229, anchor, exponent)]:
        data = [mask_of(field), mask_of(z), e % modulus, modulus, rows]
        for j in range(rows):
            bound = 500 if rows==1 else 1 << (72 if j==0 else 62)
            data.extend([bound, *lattice(e*pow(2,-j,modulus)%modulus,modulus)])
        subprocess.run([backend.resolve(), '--rational'], input='\n'.join(map(str,data))+'\n', text=True, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--rational', action='store_true')
    args = parser.parse_args()
    common, = [r for r in read('frobenius-models.json') if r['q']==1024]
    bridge = next(r for r in read('height-two-gauss-bridge.json')['elements'] if r['name']=='W0')
    field = polynomial(int(common['modulus_hex'],16))
    anchor = polynomial(int(bridge['power_basis_hex'],16))
    anchor_places(field, anchor)
    cross(args.backend, field, int(common['sparse_root_hex']['seroussi'],16))
    if args.rational:
        reconstruction(args.backend, field, anchor, bridge['logarithm'])
