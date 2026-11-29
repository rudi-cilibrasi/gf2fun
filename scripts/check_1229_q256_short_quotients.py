"""Rebuild compact q=256 sparse-root quotients and check their polynomial norm products."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from check_factor_base import DATA, irreducible, polynomial


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def degree(mask):
    d = mask.bit_length()-1
    return d//gcd(d, 24)


def check_product(value, power, factors, modulus):
    left, right = value.pow_mod(power, modulus), polynomial(1)
    groups = defaultdict(lambda: polynomial(1))
    for m, e in factors.items():
        p = polynomial(m)
        groups[e] = groups[e]*p % modulus
    for e, p in groups.items():
        if e > 0:
            right = right*p.pow_mod(e, modulus) % modulus
        elif e < 0:
            left = left*p.pow_mod(-e, modulus) % modulus
    require(left == right and not left.is_zero(), 'signed field identity fails')


def substitute(terms, rows, backend, modulus, workers):
    pivots = {int(m,16): [int(z,16) for z in a] for m, a in rows}
    require(len(pivots) == len(rows) and pivots.keys() <= terms.keys(), 'unexpected halving parent')
    result = Counter({m: 256*e for m, e in terms.items() if m not in pivots})

    def run(batch):
        lines = [' '.join(map(str, (m, *pivots[m]))) for m in batch]
        proc = subprocess.run([str(backend.resolve())], input='\n'.join(lines)+'\n',
                              text=True, stdout=subprocess.PIPE, check=True)
        expansions = {p: {} for p in batch}
        for line in proc.stdout.splitlines():
            p, h, e = map(int, line.split())
            require(e and h > 1 and p in expansions and h not in expansions[p]
                    and ((p.bit_length()-1)//2) % (h.bit_length()-1) == 0,
                    'invalid source or residual norm')
            expansions[p][h] = e
        return expansions

    labels = list(pivots)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for batch in pool.map(run, [labels[i::workers] for i in range(min(workers, len(labels)))]):
            for p, expansion in batch.items():
                require(expansion, 'empty halving expansion')
                expansion[2] = expansion.get(2,0)+256*(p.bit_length()-1)
                check_product(polynomial(p), 256, expansion, modulus)
                for h, e in expansion.items():
                    result[h] += terms[p]*e
    return {m: e for m, e in result.items() if e}


def check_stage(name, family, level, root, exponent, terms, receipt, modulus, directory):
    check_product(root, exponent, terms, modulus)
    encoded = ''.join(f'{m} {e}\n' for m,e in sorted(terms.items())).encode()
    profile = dict(sorted(Counter(degree(m) for m in terms).items()))
    require(len(terms) == receipt['terms'] and profile == {int(k):v for k,v in receipt['degrees'].items()}
            and hashlib.sha256(encoded).hexdigest() == receipt['sha256'], 'incorrect signed frontier')
    print(f'{name} {family}, level {level}, relative degree counts {profile}', flush=True)
    if directory:
        (directory/f'{name}-{family}-{level}.txt').write_bytes(encoded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', required=True, type=Path, help='compiled scripts/q256_projective_norms.cpp')
    parser.add_argument('--jobs', default=4, type=int)
    parser.add_argument('--family', help='restrict the replay to a single numerator degree')
    parser.add_argument('--export', type=Path, help='directory for signed binary-factor expansions')
    args = parser.parse_args()
    require(args.jobs > 0, 'positive worker count required')
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    with gzip.open(DATA/'degree-1229-q256-short-quotients.json.gz', 'rt') as source:
        archive = json.load(source)
    model, = (r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'],16))
    require(modulus.degree() == 1229 and irreducible(modulus), 'invalid binary field')
    x = polynomial(2)
    require((polynomial(103).pow_mod(256,modulus) + x*polynomial(4).pow_mod(256,modulus))
            % modulus == 0, 'incorrect q=256 coordinate')
    require(set(archive) == {'product','seroussi'}, 'missing root')
    for name, families in archive.items():
        root = polynomial(int(model['sparse_root_hex'][name],16))
        taps = (2,6,15) if name == 'seroussi' else (27,50,77)
        require((root.pow_mod(1229, modulus)+sum((root.pow_mod(t,modulus) for t in taps),
                     polynomial(1))) % modulus == 0, 'incorrect sparse root')
        require(not args.family or args.family in families, 'unknown quotient family')
        for family, record in families.items():
            if args.family and family != args.family:
                continue
            first, *later = record['stages']
            masks = [int(m,16) for m,_ in first['matrices']]
            require(masks and masks[0].bit_length()-1 == int(family) and len(set(masks)) == len(masks),
                    'incorrect quotient factors')
            terms = {m: 1 if i == 0 else -1 for i,m in enumerate(masks)}
            j = record['frobenius']
            require(0 <= j < 1229, 'invalid root conjugate index')
            power = 1 << j
            check_product(root, power, terms, modulus)
            for level, stage in enumerate([first, *later], 1):
                terms = substitute(terms, stage['matrices'], args.backend, modulus, args.jobs)
                power *= 256
                check_stage(name, family, level, root, power, terms, stage, modulus, args.export)


if __name__ == '__main__':
    main()
