"""Check the Product cubic against 23 individual logarithms by direct powering.

--weights checks minimal polynomial weights of the values and quotients.
--census takes individual.txt from check_1229_complete_real_secants.py --export.
--log INDEX VALUE checks a proposed partner exponent and recovers the cubic log.
Indices start at zero. Exponents can be decimal or 0x-prefixed.
"""
import argparse
import json
from collections import Counter
from hashlib import file_digest
from itertools import combinations
from math import gcd
from pathlib import Path

from check_degree_1229 import GROUP as G, PRIMES
from check_factor_base import DATA, irreducible, polynomial as poly
from period_coordinate import mask_of

CERT = DATA/'degree-1229-cubic-partners.json'
X, D, H, U = map(poly, (2, 13, 37, 10))
INV = pow(1024, -1, G)


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def forms(j, a, b):
    q = 1 << j
    f = sum(X**(i*q)*(int(a[i])+X*int(b[i]))
            for i in range(max(a.degree(), b.degree())+1))
    z = 1024//q
    return f, a*U**z+b*H**z


def verify():
    data = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    modulus = poly(int(data['modulus_hex'], 16))
    require(modulus.degree() == 1229 and irreducible(modulus), 'field')
    require((H.pow_mod(1024, modulus)+X*U.pow_mod(1024, modulus)) % modulus == 0,
            'generator equation')
    rows = json.loads(CERT.read_text())
    require(len(rows) == 23, 'size')
    offsets = [0]
    values = [D]
    partners = []
    for i, row in enumerate(rows):
        j = row['j']
        a, b, p, c, e = (int(row[k], 16) for k in ('A', 'B', 'P', 'c', 'e'))
        require(j == (7 if i == 0 else 8) and 0 < c < G and 0 < e < G
                and gcd(c, G) == 1, 'parameters')
        f, compact = forms(j, poly(a), poly(b))
        t = poly(p)
        require(f % t == 0 and irreducible(t), 'source prime')
        if not i:
            require((a, b, c) == (217, 3, 1) and f == D*t and t.degree() == 893,
                    'short identity')
            require(compact == poly(3)*poly(0x465)*poly(0x7db)*poly(0x19f98b),
                    'compact factors')
        else:
            require(2043 <= t.degree() <= 2305, 'partner degrees')
        value = t % modulus
        require(value*D.pow_mod(c, modulus) % modulus == X.pow_mod(e, modulus),
                'numerical identity')
        offsets.append(e*pow(c, -1, G) % G)
        values.append(value)
        partners.append((c, e, value))
    differences = {(b-a) % G for a, b in combinations(offsets, 2)}
    require(len(differences) == 276, 'difference count')
    for delta in differences:
        require(gcd(delta, G) == 1, 'offsets')
        y = delta
        for i in range(1229):
            require((i == 0 or y not in differences) and G-y not in differences,
                    'conjugate or reciprocal quotient')
            y = 2*y % G
    require(all(t != 0 and all(t.pow_mod(G//p, modulus) != 1 for p in PRIMES)
                for t in values), 'prime-index tests')
    print('Verified 23 partners, 276 unit differences and 96 prime-index tests')
    return modulus, partners


def weights(field, partners):
    from check_1229_subgroup_traces import minimal_polynomial

    mask = mask_of(field)

    def weight(value):
        return minimal_polynomial(mask_of(value), mask).bit_count()

    inputs = [weight(D)]+[weight(t) for _, _, t in partners]
    require(min(inputs) == 571 and max(inputs) == 659, 'input weights')
    values = [D.pow_mod(G-1, field)]+[
        t.pow_mod(pow(c, -1, G), field) for c, _, t in partners]
    inverses = [t.pow_mod(G-1, field) for t in values]
    pairs = {(k, i): weight(values[i]*inverses[k] % field)
             for k, i in combinations(range(len(values)), 2)}
    require(pairs[0, 1] == 595 and min(pairs.values()) == pairs[5, 7] == 569
            and max(pairs.values()) == 661, 'quotient weights')
    print('Input weights 571 to 659, quotient weights 569 to 661, F(g) weight 595')


def census(path):
    table = json.loads((DATA/'degree-1229-complete-real-secants.json').read_text())
    with path.open('rb') as stream:
        require(file_digest(stream, 'sha256').hexdigest() ==
                table['tables']['individual']['sha256'], 'table digest')
    fixed = {int(line.split()[0]) for line in path.read_text().splitlines()}
    require(len(fixed) == 178163 and 97 in fixed and 13 not in fixed and
            67 not in fixed, 'table')
    require(H**3+H**2*U+U**3 == D*poly(67)*poly(97), 'pullback')
    polys = [poly(i) for i in range(256)]
    count = 0
    hits = []
    for i, a in enumerate(polys[1:], 1):
        for k, b in enumerate(polys[1:], 1):
            if a.gcd(b) != 1:
                continue
            count += 1
            compact = a*U**8+b*H**8
            # At the two orbits invert the seventh Frobenius power.
            if all(compact % poly(m) and (a+b*X**z) % poly(m)
                   for m, z in ((13, 4), (67, 32))):
                continue
            f, _ = forms(7, a, b)
            terms = Counter()
            for v, weight in ((f, 1), (compact, -128)):
                for factor, mult in v.factor()[1]:
                    mask = mask_of(factor)
                    if mask not in fixed:
                        terms[mask] += weight*mult
            c = (terms.pop(13, 0)+(INV-1)*terms.pop(67, 0)) % G
            other = [m for m, v in terms.items() if v % G]
            if c and len(other) <= 1:
                hits.append((i, k, c, other))
    first = json.loads(CERT.read_text())[0]
    require(count == 32767 and hits == [(217, 3, 1, [int(first['P'], 16)])], 'census')
    print(count, 'coprime pairs, one qualifying row')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', action='store_true')
    parser.add_argument('--census', type=Path)
    parser.add_argument('--log', nargs=2, type=lambda s: int(s, 0))
    args = parser.parse_args()
    field, partners = verify()
    if args.weights:
        weights(field, partners)
    if args.census:
        census(args.census)
    if args.log:
        i, exponent = args.log
        require(0 <= i < len(partners), 'partner index')
        c, e, value = partners[i]
        require(X.pow_mod(exponent % G, field) == value, 'proposed logarithm')
        answer = (e-exponent)*pow(c, -1, G) % G
        require(X.pow_mod(answer, field) == D, 'cubic logarithm')
        print('Cubic logarithm', answer, 'index', gcd(answer, G))
