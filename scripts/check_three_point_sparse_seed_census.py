"""Replay the bounded three-point sparse-chart census in outer degrees 12--30.

Build the companion C++17 source with -O3 -fopenmp. Pass its executable as the
positional argument and set OMP_NUM_THREADS for the native scan. --degree k
selects one degree. --unfolded disables the modular sieve and uses a wider magnitude range. Every accepted polynomial is independently expanded over
GF(2); all relative-degree >1 orders are computed by full prime-index tests.
"""
import argparse
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import subprocess

from check_three_point_sparse_pullbacks import (
    RECEIPT as EARLIER, mask_of, mask_polynomial, order_index, prime_divisors, pullback, require,
)

RECEIPT = EARLIER.with_name('three-point-sparse-bounded-seed-census.json')


def irreducible_counts(k):
    counts = [0]*(k+1)
    for d in range(1,k+1):
        counts[d] = ((1<<d)-sum(j*counts[j] for j in range(1,d) if d%j==0))//d
    return counts


def field_power(exponent,modulus):
    degree = modulus.bit_length()-1
    def multiply(left,right):
        product = 0
        while right:
            if right&1:
                product ^= left
            right >>= 1
            left <<= 1
            if left>>degree:
                left ^= modulus
        return product
    result,base = 1,2
    while exponent:
        if exponent&1:
            result = multiply(result,base)
        base = multiply(base,base)
        exponent >>= 1
    return result


def binary_gcd(left,right):
    while right:
        while left.bit_length()>=right.bit_length():
            left ^= right<<(left.bit_length()-right.bit_length())
        left,right = right,left
    return left


@cache
def certified_primes(integer):
    primes = prime_divisors(integer)
    residual = integer
    for p in primes:
        require(p>=2 and all(p%d for d in range(2,isqrt(p)+1)),'integer prime trial division')
        while residual%p==0:
            residual //= p
    require(residual==1,'incomplete prime factors')
    return primes


def check_index(mask,index):
    n = mask.bit_length()-1
    irreducible = (field_power(1<<n,mask)==2 and
                   all(binary_gcd(mask,field_power(1<<(n//p),mask)^2)==1
                       for p in certified_primes(n)))
    require(irreducible==bool(index),'binary Rabin irreducibility check')
    if index:
        group = (1<<n)-1
        order = group//index
        require(group%index==0 and field_power(order,mask)==1 and
                all(field_power(order//p,mask)!=1 for p in certified_primes(group) if order%p==0),
                'binary exact-order test')


def audit(k,raw):
    first,rest = raw.split(b'\n',1)
    seeds = int(first)
    require(seeds==irreducible_counts(k)[k],'irreducible seed count')
    cases,charts,previous = [],0,None
    accepted = []
    for line in rest.splitlines():
        outer,a,b,*taps = map(int,line.split())
        key = outer,a,b
        require(previous is None or previous<key,'duplicate or unsorted chart')
        previous = key
        require(outer.bit_length()==k+1 and mask_polynomial(outer).is_irreducible(),
                'outer seed degree or irreducibility')
        require(a and b>0 and (a%2 or b%2) and len(taps) in (3,5),'signed taps or output weight')
        require(sorted(set(taps))==taps,'output support')
        mask = sum(1<<t for t in taps)
        poly = pullback(outer,a,b)
        require(mask_of(poly)==mask and poly.degree()==k*max(abs(a),b,abs(a+b)),
                'independent expansion')
        charts += 1
        accepted.append([hex(outer),a,b,hex(mask)])
        if poly.degree()>k:
            # order_index factors 2^degree-1 and proves every prime it uses.
            index = order_index(poly)
            check_index(mask,index)
            cases.append([hex(outer),a,b,hex(mask),index])
    # Relative degree one forces (a,b)=(-1,1). The involution X/(1+X)
    # preserves irreducibility, so enumerate sparse outputs here independently.
    degree_one = set()
    for weight in (3,5):
        for interior in combinations(range(1,k),weight-2):
            f = (1<<k)+1+sum(1<<i for i in interior)
            if mask_polynomial(f).is_irreducible():
                outer = mask_of(pullback(f,-1,1))
                degree_one.add((hex(outer),hex(f)))
    require(degree_one=={(m,f) for m,a,b,f in accepted if (a,b)==(-1,1)},
            'projective recovery of relative degree one')
    if k<=11:
        old = json.loads(EARLIER.read_text())['finite_exceptions'][str(k)]
        expected = sorted([m,a,b,f] for m,entries in old.items() for a,b,f,_ in entries)
        require(sorted(accepted)==expected,'independent unbounded Cartier automata')
    ranks = [v[-1] for v in cases]
    return {'seeds':seeds,'charts':charts,'sha256':sha256(raw).hexdigest(),
            'nontrivial':len(cases),'irreducible':sum(i>0 for i in ranks),
            'primitive':sum(i==1 for i in ranks),'rows':cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('--degree',type=int,choices=range(8,31))
    parser.add_argument('--unfolded',action='store_true')
    args = parser.parse_args()
    receipt = json.loads(RECEIPT.read_text())
    for k in [args.degree] if args.degree else sorted(map(int,receipt)):
        raw = subprocess.check_output([args.backend.resolve(),str(k)]+(['--unfolded'] if args.unfolded else []))
        summary = audit(k,raw)
        if str(k) in receipt:
            require(summary==receipt[str(k)],f'bounded census receipt for degree {k}')
        print(f"degree {k}: {summary['seeds']} seeds, {summary['nontrivial']} charts of relative "
              f"degree greater than 1, {summary['irreducible']} irreducible, {summary['primitive']} primitive",
              flush=True)


if __name__=='__main__':
    main()
