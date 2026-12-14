"""Verify primitive short sums for every translate in degree 1229.

Run check_1229_short_primitive.py --counter PATH to regenerate the
underlying irreducible counts with check_1229_short_counts.cpp.
"""
import json
from argparse import Namespace
from fractions import Fraction
from math import gcd, prod

from flint import fmpz

from check_1229_order_358701 import J, windows
from check_1229_short_primitive import (
    COFACTOR, DATA, GROUP, PRIMES, WEIGHTS, count, irreducible_counts, require,
)

CERT = DATA / 'degree-1229-translated-sums.json'
LARGE = 55 * 10**20


def moment(cells, length, limit, floor):
    y = {}
    for t, i, a in cells:
        require(all(type(x) is int for x in (t, i, a)) and 0 <= i <= length and a > 0
                and (t, i) not in y, 'invalid weight')
        y[t, i] = a
    total = [0]*(length+1)
    for (_, i), a in y.items():
        total[i] += a
    norm = sum(a*a << (80-i%2) for (_, i), a in y.items())
    cost = 1227*norm
    charges = {}
    for k in range(1, length+1):
        def term(i, a, b):
            return a*b << (81-(k+i%2+(i+k)%2)//2)

        penalty = sum(term(i, b, total[i+k]) for i, b in enumerate(total[:-k]))
        loops = sum(term(i, a, y.get((t, i+k), 0)) for (t, i), a in y.items())
        cost += Fraction((1+2**k)*penalty, floor)-loops
        if k <= limit:
            charges[k] = k*sum(term(i, a, y.get((t+1, i+k), 0)) for (t, i), a in y.items())
    require(cost > 0, 'invalid cost')
    return charges, cost


def main():
    windows(Namespace(replay=False))
    require(prod(PRIMES)*COFACTOR == GROUP and gcd(prod(PRIMES), COFACTOR) == 1
            and all(fmpz(p).is_prime() for p in PRIMES), 'factorization')
    require(min(*PRIMES[2:], J) > LARGE and LARGE**14 > COFACTOR, 'large primes')
    require(PRIMES[:2] == (36871, 46703)
            and sum(Fraction(1, p) for p in PRIMES[:2]) < Fraction(2, 41200), 'small primes')
    rows = json.loads(WEIGHTS.read_text())['counts']
    require([d for d, *_ in rows] == list(range(2, 31)), 'degree list')
    families = (irreducible_counts(24), {d: b for d, a, b, c in rows if d <= 25},
                {d: a for d, a, b, c in rows})
    archive = json.loads(CERT.read_text())
    require(len(archive) == 6, 'weight count')
    for i, counts in enumerate(families):
        d = max(counts)
        large = moment(archive[2*i], 156, d, LARGE)
        small = moment(archive[2*i+1], 54, d, 41200)
        result = count(counts, [(15, large), (2, small)])
        require(result == (22483, 4628, 12076)[i], "translate count")
        print(d, result)


if __name__ == '__main__':
    main()
