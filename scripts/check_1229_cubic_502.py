"""Verify a degree-502 reduction of the Product cubic.

--census takes the individual.txt export of check_1229_complete_real_secants.py.
Use --log to supply a candidate exponent of the degree-502 factor.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from hashlib import file_digest
import json
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_cubic_partners import CERT, D, G, H, INV, PRIMES, U, X, require
from check_1229_subgroup_traces import minimal_polynomial
from check_factor_base import DATA, irreducible, polynomial as poly
from period_coordinate import mask_of


def verify():
    m = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())[
        'modulus_hex'], 16)
    f = poly(m)
    require(f.degree() == 1229 and irreducible(f), 'field')
    source = X+1+X**512*(X**2+X+1)
    compact = U**2*(H**2+U**2)+X*(H**4+H**2*U**2+U**4)
    require(compact == X*poly(0x11871f), 'compact')
    p, rem = divmod(source, D*poly(31)*poly(47))
    require(not rem and p.degree() == 502 and irreducible(p), 'source')
    logs = full_logarithms()
    e = (512*(1+logs[0x11871f])-2048*(1+2*logs[3])) % G
    k = (e-logs[31]-logs[47]) % G
    require(gcd(e, G) == gcd(k, G) == 1 and X.pow_mod(e, f) == source
            and X.pow_mod(k, f) == D*p, 'primitive identities')
    rows = json.loads(CERT.read_text())
    require(len(rows) == 23 and all(gcd(G, k-int(r['e'], 16)*pow(int(r['c'], 16), -1, G))
                                    == 1 for r in rows), 'previous offsets')
    require(all(p.pow_mod(G//q, f) != 1 for q in PRIMES), 'prime tests')
    weights = [minimal_polynomial(mask_of(t), m).bit_count() for t in (source, D*p, p)]
    require(weights == [613, 617, 671], 'minimal polynomials')
    print('Primitive offsets', hex(e), hex(k))
    print('Minimal polynomial weights', weights)
    return f, p, k


@lru_cache(maxsize=1)
def setup(path):
    with path.open('rb') as stream:
        table = json.loads((DATA/'degree-1229-complete-real-secants.json').read_text())
        require(file_digest(stream, 'sha256').hexdigest() ==
                table['tables']['individual']['sha256'], 'table digest')
    fixed = {int(line.split()[0]) for line in path.read_text().splitlines()}
    require(97 in fixed and 13 not in fixed and 67 not in fixed, 'seeds')
    require(H**3+H**2*U+U**3 == D*poly(67)*poly(97), 'pullback')
    polys = list(map(poly, range(256)))
    pairs = [(i, k) for i in range(1, 256) for k in range(1, 256)
             if polys[i].gcd(polys[k]) == 1]
    require(len(pairs) == 32767, 'coprime pairs')
    return fixed, polys, pairs


def block(job):
    path, j, start = job
    fixed, polys, pairs = setup(path)
    hits = []
    q = 1 << j
    z = 1024//q
    basis = [H**(z*i)*U**(z*(7-i)) for i in range(8)]
    pull = [sum(basis[i] for i in range(8) if k >> i & 1) for k in range(256)]
    for i, k in pairs[start::16]:
        source = polys[i]+polys[k]*X**q
        compact = pull[i]+X*pull[k]
        if all(source % t and compact % t for t in (D, polys[67])):
            continue
        terms = Counter()
        sides = sorted(((source, 1), (compact, -q)), key=lambda pair: pair[0].degree())
        for v, weight in sides:
            for t, mult in v.factor()[1]:
                mask = mask_of(t)
                if mask not in fixed:
                    terms[mask] += mult*weight
            if len(terms.keys()-{13, 67}) > 1:
                break
        else:
            c = (terms.pop(13, 0)+(INV-1)*terms.pop(67, 0)) % G
            if c:
                hits.append((j, i, k, c))
    return hits


def census(path, workers):
    jobs = [(path, j, start) for start in range(16) for j in range(5, 11)]
    with ProcessPoolExecutor(workers) as pool:
        hits = sorted(t for part in pool.map(block, jobs) for t in part)
    print('196602 rational forms, qualifying rows', hits)
    require(hits == [(9, 3, 7, 1), (10, 5, 21, 2)], 'qualifying rows')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=lambda s: int(s, 0))
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--census', type=Path)
    args = parser.parse_args()
    field, partner, offset = verify()
    if args.log is not None:
        require(X.pow_mod(args.log % G, field) == partner, 'partner logarithm')
        result = (offset-args.log) % G
        require(X.pow_mod(result, field) == D, 'cubic logarithm')
        print('Cubic logarithm', result, 'index', gcd(result, G))
    if args.census:
        census(args.census, args.workers)
