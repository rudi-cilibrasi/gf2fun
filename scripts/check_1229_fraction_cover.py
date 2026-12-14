"""Certify a cover by 210 logged factors using exact integer arithmetic.

Use python-flint 0.9.0. Pass --log K to output a reduced fraction for g^K.
The complete factor-base log and three-prime verifiers check the input logs.
"""
import argparse
from fractions import Fraction
from gzip import decompress
from itertools import accumulate
import json
from math import gcd, isqrt, prod

from flint import fmpq, fmpz_mat

from check_1229_complete_factor_base_logs import full_logarithms
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA

ARCHIVE = DATA/'degree-1229-fraction-cover.json.gz'
DIM = 210


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def counting(degrees):
    ways = [1]+[0]*15001
    mu = [1]
    for d in degrees:
        for j in range(d, len(ways)):
            ways[j] += ways[j-d]
        mu.extend([0]*d)
        for j in range(len(mu)-1, d-1, -1):
            mu[j] -= mu[j-d]
    totals = list(accumulate(ways))

    def size(h):
        return sum(a*totals[h-j]**2 for j, a in enumerate(mu))

    require(COFACTOR < 2**(70*14), 'number of unknown primes')
    failure = sum(Fraction(1, p) for p in PRIMES)+Fraction(13, 2**70)
    require(size(15000)*10000 < 9984*GROUP < (1-failure)*10000*GROUP
            and size(15001) > GROUP, 'counting threshold')


def certificate(degrees, logs):
    rows = json.loads(decompress(ARCHIVE.read_bytes()))
    require(len(rows) == DIM and all(len(row) == DIM for row in rows), 'matrix shape')
    for row in rows:
        require(all(type(x) is int and x % d == 0 for x, d in zip(row, degrees)),
                'nonintegral exponent')
        require(sum((x//d)*l for x, d, l in zip(row, degrees, logs)) % GROUP == 0,
                'not a relation')
    matrix = fmpz_mat(rows)
    require(abs(matrix.det()) == GROUP*prod(degrees), 'wrong index')
    extended = fmpz_mat([row+[-sum(row)] for row in rows])
    lu, determinant, permutation, rank = (extended*extended.transpose())._fflu()
    require(rank == DIM and permutation == list(range(DIM))
            and determinant == (DIM+1)*(GROUP*prod(degrees))**2, 'Gram determinant')
    delta = [1]+[lu[i, i] for i in range(DIM)]
    require(all(d > 0 for d in delta), 'nonpositive leading minor')
    trace = sum(fmpq(delta[i+1], delta[i]) for i in range(DIM))
    height = isqrt(int((DIM+1)*trace/16))
    require(height == 196731, 'height certificate')
    print(f'Certified height interval [15001, {height}]', flush=True)
    return matrix, lu, height


def reduce_log(k, matrix, lu, degrees, logs, bound):
    target = fmpz_mat(1, DIM, [k % GROUP]+[0]*(DIM-1))
    coeff = (target*matrix.inv()).tolist()[0]
    rounded = [0]*DIM
    for i in reversed(range(DIM)):
        # Strict lower triangle of fraction-free LU stores mu[j,i]*Delta[i+1].
        projection = sum((coeff[j]-rounded[j])*lu[j, i] for j in range(i+1, DIM))
        adjusted = coeff[i]+fmpq(projection)/lu[i, i]
        rounded[i] = int((adjusted+fmpq(1, 2)).floor())
    remainder = (target-fmpz_mat(1, DIM, rounded)*matrix).tolist()[0]
    signed = [int(x)//d for x, d in zip(remainder, degrees)]
    require(all(x == d*a for x, d, a in zip(remainder, degrees, signed)), 'degree scaling')
    positive, negative = [sum(l*max(0, sign*a) for l, a in zip(logs, signed))
                          for sign in (1, -1)]
    require((positive-negative-k) % GROUP == 0, 'wrong logarithm')
    sizes = [sum(max(0, sign*int(x)) for x in remainder) for sign in (1, -1)]
    require(max(sizes) <= bound, 'height')
    shifts = [s for s in range(35) if gcd((positive+s)*(negative+s), GROUP) == 1]
    require(shifts, 'no primitive shift')
    print('Numerator and denominator degrees', *sizes, 'first primitive shift', shifts[0])
    return signed, sizes, shifts[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=int)
    args = parser.parse_args()
    table = full_logarithms()
    masks = sorted(table)[:DIM]
    degrees = [p.bit_length()-1 for p in masks]
    logs = [table[p] for p in masks]
    require(logs[0] == 1 and all(gcd(e, GROUP) == 1 for e in logs), 'primitive inputs')
    counting(degrees)
    matrix, lu, bound = certificate(degrees, logs)
    if args.log is None:
        record = json.loads((DATA/'degree-1229-three-prime-logarithms.json').read_text())
        k = record['roots']['product']['logarithm_modulo_product']*(GROUP//record['modulus'])
    else:
        k = args.log
    powers, sizes, shift = reduce_log(k, matrix, lu, degrees, logs, bound)
    if args.log is None:
        require(sizes == [83745, 84109] and shift == 0, 'projection example')
    else:
        print(json.dumps({hex(p): a for p, a in zip(masks, powers) if a}))


if __name__ == '__main__':
    main()
