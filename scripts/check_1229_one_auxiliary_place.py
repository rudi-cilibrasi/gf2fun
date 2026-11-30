"""Classify degree-1229 pentanomials admitting a unit equation with a single
auxiliary irreducible of degree 2 through 14, besides X, X+1 and infinity.
Pass --place MASK to inspect one place. The full census uses --jobs workers.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import reduce
from hashlib import sha256
import json
from operator import xor

from check_1229_projection_classes import support_table
from check_1229_smooth_unit_equations import ATLAS_SHA, N, factor_base, sparse
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import R, X, mask_polynomial, multiply_by_binomial, require


def remove_x_plus_one(value):
    """Remove every X+1. Division by X+1 uses suffix parity sums."""
    while value.bit_count() % 2 == 0:
        value >>= 1
        shift = 1
        while shift < value.bit_length():
            value ^= value >> shift
            shift *= 2
    return value


def single_place(place):
    degree = place.bit_length()-1
    bound = N+degree+1
    interior = []
    for j in range(1, degree+1):
        if place >> j & 1:
            interior.append(j)
    # Only sparse outputs go to the irreducible-support atlas in the parent.
    rows = []
    def record(value, a, b, c):
        if value.bit_length() == N+1 and value.bit_count() == 5:
            t = value ^ 1 ^ (1 << N)
            taps = []
            while t:
                bit = t & -t
                taps.append(bit.bit_length()-1)
                t -= bit
            rows.append((tuple(taps), (a, b, c)))

    pp = 1
    for c in range(1, bound//degree+1):
        pp = reduce(xor, (pp << j for j in interior), pp)
        for cs in (1, -1):
            sign_c = cs*c
            for bs in (1, -1):
                # X^a U + V in lowest terms has no finite marked zero
                # when a,b,c are all nonzero. Only degree N can qualify.
                u, v = (pp, 1) if cs == 1 else (1, pp)
                for b in range(1, bound+1):
                    if bs == 1:
                        u ^= u << 1
                    else:
                        v ^= v << 1
                    du, dv = u.bit_length()-1, v.bit_length()-1
                    if du >= bound or dv > bound:
                        break
                    if dv == N:
                        allowed = range(1, N-du)
                    else:
                        a = max(N, dv)-du
                        allowed = (a,) if a > 0 else ()
                    for a in allowed:
                        if (a | b | c) & 1:
                            record((u << a) ^ v, a, bs*b, sign_c)
            # Exactly one of the X and X+1 exponents vanishes. Test the
            # height shell even when the fibre contains that finite point.
            deg_pp = degree*c
            if cs == 1:
                lo, hi = max(1, N-deg_pp), bound-deg_pp
            else:
                lo, hi = (N if deg_pp < N else 1), bound
            for a in range(lo, hi+1):
                if not (a | c) & 1:
                    continue
                if cs == 1:
                    at_one = (pp << a) ^ 1
                    at_zero = multiply_by_binomial(pp, a) ^ 1
                else:
                    at_one = (1 << a) ^ pp
                    at_zero = multiply_by_binomial(1, a) ^ pp
                record(remove_x_plus_one(at_one), a, 0, sign_c)
                record(at_zero // (at_zero & -at_zero), 0, a, sign_c)
    return place, rows


def verify_identity(place, taps, powers):
    factors = (X, X+1, mask_polynomial(place))
    numerator, denominator = R.one(), R.one()
    for factor, exponent in zip(factors, powers, strict=True):
        if exponent > 0:
            numerator *= factor**exponent
        elif exponent < 0:
            denominator *= factor**(-exponent)
    f = sparse(taps)
    require(f.is_irreducible(), 'positive output is reducible')
    quotient, remainder = divmod(numerator+denominator, f)
    require(not remainder and not quotient.is_zero(), 'unit equation fails at the root')
    for factor in factors:
        while quotient % factor == 0:
            quotient //= factor
    require(quotient.is_one(), 'fibre contains another unmarked place')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--place', type=lambda s: int(s, 0))
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.place is None:
        places = factor_base('14')[2:]
    else:
        places = [args.place]
        if not (args.place > 0 and 2 <= args.place.bit_length()-1 <= 14
                and mask_polynomial(args.place).is_irreducible()):
            parser.error('--place must be a monic irreducible of degree 2 through 14')
    require(sha256((DATA/'degree-1229-irreducible-supports.csv.gz').read_bytes()).hexdigest()
            == ATLAS_SHA, 'incorrect sparse support archive')
    atlas = set()
    for a, b, c, _ in support_table():
        atlas.add((a, b, c))
        atlas.add((N-c, N-b, N-a))
    found = []
    with ProcessPoolExecutor(args.jobs) as workers:
        for p, rows in workers.map(single_place, places, chunksize=1):
            for taps, powers in rows:
                if taps in atlas:
                    verify_identity(p, taps, powers)
                    found.append([hex(p), list(taps), list(powers)])
    published = json.loads((DATA/'degree-1229-one-auxiliary-place.json').read_text())
    expected = [r for r in published if args.place is None or int(r[0], 16) == args.place]
    require(sorted(found) == sorted(expected), 'single-place census differs')
    if args.place is not None:
        print(f'Identities at {hex(args.place)}: {json.dumps(sorted(found))}')
    else:
        print(f'{len(places)} auxiliary places and {len(found)} oriented identities.')


if __name__ == '__main__':
    main()
