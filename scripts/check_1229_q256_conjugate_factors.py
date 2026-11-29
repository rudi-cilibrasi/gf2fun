"""Verify cubic-cover reductions on two sparse roots in the q=256 coordinate."""

import argparse
from collections import Counter, defaultdict
from functools import cache
import gzip
import hashlib
from itertools import combinations
import json
from math import gcd

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@cache
def base_label(h):
    p = polynomial(h)
    require(0 < p.degree() <= 24 and 24 % p.degree() == 0 and irreducible(p),
            'invalid binary linear-norm label')
    return True


def verify_product(target, power, entries, modulus, count, digest):
    require(gcd(power, GROUP) == 1 and power > 0, 'invalid target power')
    buckets = defaultdict(lambda: polynomial(1))
    computed = hashlib.sha256()
    previous = size = 0
    for h, e in entries:
        require(h > previous and e, 'unordered, repeated or empty base term')
        base_label(h)
        previous = h
        size += 1
        computed.update(f'{h} {e}\n'.encode())
        buckets[e] = buckets[e]*polynomial(h) % modulus
    require(size == count and computed.hexdigest() == digest, 'wrong signed product digest or count')
    lhs, rhs = polynomial(target).pow_mod(power, modulus), polynomial(1)
    for e, p in buckets.items():
        if e < 0:
            lhs = lhs*p.pow_mod(-e, modulus) % modulus
        else:
            rhs = rhs*p.pow_mod(e, modulus) % modulus
    require(lhs == rhs and not lhs.is_zero(), 'signed product fails in the original field')


def all_products(archive, known, modulus):
    records = {int(h, 16): (power, count, digest)
               for h, (power, count, digest) in archive['base_products'].items()}
    require(records.keys() == known, 'missing or spurious products')
    seen, labels = set(), set()
    total = 0
    target = None
    entries = []
    with gzip.open(DATA/'degree-1229-q256-conjugate-products.txt.gz', 'rt') as stream:
        for line in stream:
            if line.startswith('# '):
                if target is not None:
                    power, count, digest = records[target]
                    verify_product(target, power, entries, modulus, count, digest)
                target = int(line[2:], 16)
                require(target in records and target not in seen, 'unknown or repeated target')
                seen.add(target)
                h, entries = 0, []
            else:
                require(target is not None, 'missing target header')
                gap, e = map(int, line.split())
                h += gap
                entries.append((h, e))
                labels.add(h)
                total += 1
    if target is not None:
        power, count, digest = records[target]
        verify_product(target, power, entries, modulus, count, digest)
    require(seen == known and (total, len(labels)) == (786210, 313007), 'wrong product coverage')
    print(f'All {len(seen)} products verified with {total} signed entries and {len(labels)} base labels.')


def cover(target, parameters, field, ring, modulus, known):
    first, second, index = parameters
    require(0 <= first < second <= 3 and index >= 0, 'invalid cubic pencil')
    a, b = [[field.zero() for _ in range(4)] for _ in range(2)]
    a[first] = b[second] = field.one()
    for row, free in [(a, [i for i in range(first+1, 4) if i != second]),
                      (b, range(second+1, 4))]:
        for i in free:
            value, index = index % 16, index // 16
            row[i] = field([(value >> j) & 1 for j in range(4)])
    require(index == 0, 'noncanonical pencil index')
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    compact, encoded = ring.zero(), ring.zero()
    for j, k in combinations(range(4), 2):
        c = a[j]*b[k]+a[k]*b[j]
        for s in range(k-j):
            u, v = k-1-s, j+s
            compact += c*h0**u*h1**(2-u)*t**v
            encoded += c*t**(9*u+v)
    compact = coefficient_norm(compact, 4)
    encoded = coefficient_norm(encoded, 4)
    # The second bidegree of the four-conjugate product is at most eight.
    source = polynomial(sum(int(c) << (256*(j//9)+j%9) for j, c in enumerate(encoded)))
    require(not compact.is_zero() and compact.pow_mod(256, modulus)
            == polynomial(2).pow_mod(4096, modulus)*source % modulus, 'cover identity fails')
    require(all(16 % p.degree() == 0 or 24 % p.degree() == 0 for p, _ in source.factor()[1]),
            'unsupported source')
    factors = {mask_of(p): int(e) for p, e in compact.factor()[1]
               if 16 % p.degree() and 24 % p.degree()}
    require(factors.keys()-known == {target} and gcd(256*factors[target], GROUP) == 1,
            'cubic cover does not isolate its designated factor')
    known.add(target)


def audit_roots(archive, model, modulus, known, census):
    x = polynomial(2)
    for name, taps in [('product', (27, 50, 77)), ('seroussi', (2, 6, 15))]:
        root = polynomial(int(model['sparse_root_hex'][name], 16))
        require((root.pow_mod(1229, modulus)+sum((root.pow_mod(i, modulus) for i in taps),
                polynomial(1))) % modulus == 0, 'wrong sparse root')
        declared = {int(h, 16): j for h, j in archive['targets'][name].items()}
        require(declared.keys() <= known, 'uncertified target listed for this root')
        observed, hits, best, best_indices = {}, 0, 1229, []
        current = root
        probes = [(h, polynomial(h)) for h in sorted(known)]
        index, limit = archive['closest'][name]
        for j in range(1229):
            here = [h for h, p in probes if (current % p).is_zero()]
            for h in here:
                observed.setdefault(h, j)
            hits += bool(here)
            if census or j == index:
                factors = current.factor()[1]
                maximum = max(p.degree()//gcd(p.degree(), 24) for p, _ in factors)
                if j == index:
                    require(maximum == limit, 'wrong maximum degree at the stated index')
                    print(name, 'conjugate', j, 'binary degrees',
                          sorted(p.degree() for p, e in factors for _ in range(e)))
                if maximum < best:
                    best, best_indices = maximum, []
                if maximum == best:
                    best_indices.append(j)
            current = current.pow_mod(2, modulus)
        require(current == root and declared == observed, 'incorrect factor occurrences')
        if census:
            require(best == limit and best_indices == [index], 'wrong minimizer over the complete orbit')
        print(name, 'has', len(observed), 'distinct new factors in', hits, 'conjugates')
        j, shift, u, v, bound, count = archive['quotients'][name]
        a, b = polynomial(int(u, 16)), polynomial(int(v, 16))
        require(a.gcd(b).is_one() and root.pow_mod(1 << j, modulus)*x.pow_mod(shift, modulus)*b
                % modulus == a, 'incorrect rational representative')
        places = [p.degree()//gcd(p.degree(), 24) for f in (a, b) for p, _ in f.factor()[1]]
        require(max(places) == bound and sum(d > 1 for d in places) == count, 'wrong quotient profile')
        print(name, 'specified quotient relative degrees above one', sorted(d for d in places if d > 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census', action='store_true', help='factor every reduced conjugate of both roots')
    parser.add_argument('--all-products', action='store_true',
                        help='multiply all 29 signed linear-base products in the original field')
    args = parser.parse_args()
    archive = json.loads((DATA/'degree-1229-q256-conjugate-factors.json').read_text())
    model, = (r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'], 16))
    require(modulus.degree() == 1229 and irreducible(modulus), 'invalid binary field')
    field, ring = field_context(4, 0x13)
    known = set()
    for target, *params in archive['proof']:
        cover(int(target, 16), params, field, ring, modulus, known)
    require(len(known) == 29, 'wrong coupled cover count')
    audit_roots(archive, model, modulus, known, args.census)
    with gzip.open(DATA/'degree-1229-q256-degree-ten-product.txt.gz', 'rb') as stream:
        data = stream.read()
    target, exponent = int(archive['pure_target'], 16), archive['power']
    require(target in known, 'invalid pure-base target')
    verify_product(target, exponent, (map(int, l.split()) for l in data.splitlines()), modulus,
                   archive['terms'], archive['signed_sha256'])
    print(f'{target:#x} to the power {exponent} uses {archive["terms"]} verified cubic-base labels.')
    if args.all_products:
        all_products(archive, known, modulus)


if __name__ == '__main__':
    main()
