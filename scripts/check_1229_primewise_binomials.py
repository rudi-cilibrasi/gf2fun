"""Test degree-1229 binomial quotients modulo every prime of the cofactor.

With CPython 3.11, gmpy2 and python-flint 0.9.0, the default rebuilds the
exact product classes, checks the archived residues and extracts the planted
factor in a small control. Add --replay to recompute the full discriminant.
--cross also recomputes the resultant against the three-digit classes.
--known-primes checks both larger known primes with direct modular hashing.
--reciprocal recomputes the two reciprocal-trace products (about 10 GiB). The full arithmetic needs approximately 8 GiB of RAM.
"""
import argparse
import json
from itertools import islice
from math import gcd
from pathlib import Path

import gmpy2
from flint import fmpz_mod_poly_ctx

from check_1229_sparse_exponents import COFACTOR, GROUP, N, PRIMES, representatives

RECEIPT = Path(__file__).resolve().parents[1]/'data/degree-1229-primewise-binomials.json'


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def canonical(value):
    """Least rotation or complemented rotation of the cyclic binary word."""
    value %= GROUP
    if not value:
        return 0
    transitions = value ^ (((value << 1) & GROUP) | (value >> (N-1)))
    best = GROUP
    # A least word starts at an endpoint of a run of equal digits.
    while transitions:
        bit = transitions & -transitions
        shift = bit.bit_length()-1
        rotated = (value >> shift) | ((value & ((1 << shift)-1)) << (N-shift))
        best = min(best, rotated, GROUP-rotated)
        transitions -= bit
    return best


def product_classes(words, modulus):
    tags = [int(gmpy2.powmod(x,2*N,modulus)) for x in words]
    table = {}
    for i, tag in enumerate(tags):
        for j in range(i+1):
            key = tag*tags[j] % modulus
            if key in table:
                a,b = divmod(table[key],len(words))
                require(canonical(words[a]*words[b])==canonical(words[i]*words[j]),
                        'two products have the same modular tag without a common integral rotation')
            else:
                table[key] = i*len(words)+j
    return table


def root_polynomial(points, modulus):
    ring = fmpz_mod_poly_ctx(modulus)
    level = [ring([-v,1]) for v in points]
    while len(level)>1:
        next_level = [level[i]*level[i+1] for i in range(0,len(level)-1,2)]
        if len(level)%2:
            next_level.append(level[-1])
        level = next_level
    return level[0]


def evaluated_product(poly, points, modulus, chunk):
    residue = gmpy2.mpz(1)
    modulus = gmpy2.mpz(modulus)
    for start in range(0,len(points),chunk):
        for value in poly.multipoint_evaluate(points[start:start+chunk]):
            residue = residue*int(value)%modulus
    return int(residue)


def outside_triples(words, table, modulus):
    other = []
    overlap = 0
    for exponent in representatives(3):
        tag = int(gmpy2.powmod(exponent,2*N,modulus))
        if tag in table:
            i,j = divmod(table[tag],len(words))
            require(canonical(exponent)==canonical(words[i]*words[j]),
                    'three-digit intersection fails modulo the full order')
            overlap += 1
        else:
            other.append(tag)
    return other,overlap


def verify(control, replay, cross):
    record = json.loads(RECEIPT.read_text())['control' if control else 'cofactor']
    words = list(representatives(2))
    modulus = COFACTOR
    expected_gcd = 1
    if control:
        words = words[:34]
        modulus *= PRIMES[0]
        expected_gcd = PRIMES[0]
    table = product_classes(words,modulus)
    points = list(table)
    pairs = len(words)*(len(words)+1)//2
    require((len(points),pairs-len(points))==(record['product_classes'],record['coincidences']),
            'incorrect product class count')
    delta = int(record['discriminant'])
    require(0<=delta<modulus and gcd(delta,modulus)==record['gcd']==expected_gcd,
            'incorrect derivative product or gcd')
    if replay or cross:
        f = root_polynomial(points,modulus)
    if replay:
        require(evaluated_product(f.derivative(),points,modulus,len(points))==delta,
                'derivative product differs from the receipt')
    if not control and 'cross' in record:
        value = int(record['cross'])
        require(0<=value<modulus and gcd(value,modulus)==record['cross_gcd']==1,
                'incorrect three-digit resultant or gcd')
        other,overlap = outside_triples(words,table,modulus)
        require((overlap,len(other))==(record['overlap'],record['new_count']),
                'incorrect three-digit intersection')
        if cross:
            require(evaluated_product(f,other,modulus,(len(other)+1)//2)==value,
                    'three-digit resultant differs from its receipt')
        print(f'{overlap} exact three-digit product overlaps and {len(other)} additional tags.')
    print(f'{len(points)} classes from {pairs} products; derivative-product gcd {expected_gcd}.')


def same_reciprocal_class(a, b, c, d):
    return canonical(a*d)==canonical(b*c) or canonical(a*c)==canonical(b*d)


def trace_tags(modulus, control=False):
    """Quotient by inversion, checking all exact integral cross products."""
    words = list(representatives(2))
    triples = representatives(3)
    if control:
        words = words[:35]
        triples = islice(triples,100)
    triple_by_trace = {}
    for word in triples:
        tag = int(gmpy2.powmod(word,2*N,modulus))
        trace = int((tag+gmpy2.invert(tag,modulus))%modulus)
        if trace in triple_by_trace:
            require(same_reciprocal_class(word,1,triple_by_trace[trace],1),
                    'false reciprocal match between three-digit words')
        else:
            triple_by_trace[trace] = word
    require(2 in triple_by_trace and modulus-2 not in triple_by_trace, 'unexpected involution')
    tags = [gmpy2.powmod(word,2*N,modulus) for word in words]
    inverses = [gmpy2.invert(tag,modulus) for tag in tags]
    quotient_by_trace = {}
    for i,tag in enumerate(tags):
        for j in range(i+1):
            trace = int((tag*inverses[j]+tags[j]*inverses[i])%modulus)
            if trace in quotient_by_trace:
                a,b = divmod(quotient_by_trace[trace],len(words))
                require(same_reciprocal_class(words[a],words[b],words[i],words[j]),
                        'false reciprocal match between binomial quotients')
            else:
                quotient_by_trace[trace] = i*len(words)+j
    require(modulus-2 not in quotient_by_trace,'binomial quotient has trace minus two')
    overlap = set(triple_by_trace).intersection(quotient_by_trace)
    for trace in overlap:
        i,j = divmod(quotient_by_trace[trace],len(words))
        require(same_reciprocal_class(words[i],words[j],triple_by_trace[trace],1),
                'false binomial quotient and three-digit intersection')
    dimensions = (len(triple_by_trace),len(quotient_by_trace),len(overlap))
    require(dimensions==((100,578,35) if control else (1000824,750925,2455)),
            'incorrect reciprocal class census')
    remaining = [trace for trace in quotient_by_trace if trace not in triple_by_trace]
    return list(triple_by_trace)+[modulus-2],remaining


def verify_reciprocals(record, control, replay):
    modulus = COFACTOR*PRIMES[0] if control else COFACTOR
    expected = PRIMES[0] if control else 1
    points,remaining = trace_tags(modulus,control)
    require(len(points)==record['e3_trace']+1 and len(remaining)==record['additional_q'],
            'incorrect reciprocal trace array sizes')
    if replay:
        polynomial = root_polynomial(points,modulus)
    for is_cross,key in [(False,'discriminant'),(True,'cross')]:
        data = remaining if is_cross else points
        residue = int(record[key])
        require(0<=residue<modulus and gcd(residue,modulus)==expected,
                'incorrect reciprocal product or gcd')
        if replay:
            f = polynomial if is_cross else polynomial.derivative()
            require(evaluated_product(f,data,modulus,len(data))==residue,
                    'reciprocal trace product differs from the receipt')
    print(f'Reciprocal derivative and cross-product gcds {expected}.')


def known_primes():
    expected = json.loads(RECEIPT.read_text())['known_large_primes']
    words = list(representatives(2))
    for prime in PRIMES[2:]:
        table = product_classes(words,prime)
        other,overlap = outside_triples(words,table,prime)
        require(len(set(other))==len(other) and 0 not in table and 0 not in other,
                'three-digit classes repeat or vanish at the large prime')
        require([len(table),len(other)+overlap,overlap]==expected[str(prime)],
                'large-prime census differs from its receipt')
        trace_tags(prime)
        print(f'Prime {prime} has the same product, quotient and reciprocal classes.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay',action='store_true')
    p.add_argument('--cross',action='store_true')
    p.add_argument('--known-primes',action='store_true')
    p.add_argument('--reciprocal',action='store_true',help='rebuild both reciprocal trace products')
    args = p.parse_args()
    verify(True,True,False)
    verify(False,args.replay,args.cross)
    receipts = json.loads(RECEIPT.read_text())
    verify_reciprocals(receipts['reciprocal_control'],True,True)
    verify_reciprocals(receipts['reciprocal_cofactor'],False,args.reciprocal)
    if args.known_primes:
        known_primes()


if __name__=='__main__':
    main()
