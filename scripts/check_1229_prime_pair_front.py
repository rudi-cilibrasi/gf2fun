"""Check the prime-pair divisor interval and mixed orders from its nine-window starting point.

The default verifies the receipts, wheel, planted factors, and earlier order bounds.
Use --replay to recompute all products, or --replay-extension for the six later intervals.
"""
import argparse
import json
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

import gmpy2
from flint import fmpz, fmpz_mod_poly_ctx

from batch_degree_1229 import extend_samples
from check_1229_secondary_orders import DATA as SECONDARY_DATA, check as check_secondary
from check_1229_semismooth import COFACTOR, STEP, later_base
from check_1229_small_factor_floor import verify_archive


DATA = Path(__file__).resolve().parents[1] / 'data/degree-1229-prime-pair-front.json'
WHEEL = 4 * 3 * 5 * 7 * 11
CLASSES = 135
DOUBLINGS = 13
I, J = 2**17, 2**15


def wheel_offsets(start):
    """Offsets for which the candidate index q and 1+2458q survive the wheel."""
    def allowed(q):
        return q % 4 == 3 and gcd(q * (1 + STEP*q), WHEEL//4) == 1

    offsets = [j for j in range(1, WHEEL+1) if allowed(start+j)]
    if len(offsets) != CLASSES:
        raise ArithmeticError('incorrect number of wheel classes')
    return offsets


def prime_pair_product(modulus, start, doublings, method):
    offsets = wheel_offsets(start)
    constants = [1 + STEP*(start+j) for j in offsets]
    degree = len(offsets)
    ring = fmpz_mod_poly_ctx(modulus)
    modulus = fmpz(modulus)
    values = []
    for j in range(degree+1):
        value = fmpz(1)
        for coefficient in constants:
            value = value * (coefficient + STEP*WHEEL*j) % modulus
        values.append(value)

    for _ in range(doublings):
        # The polynomial describes the product for one block of wheels.
        # Concatenating two blocks doubles its degree and doubles the stride.
        extended = extend_samples(values, 4*degree+1, ring, modulus, method)
        degree *= 2
        values = [extended[2*j] * extended[2*j+1] % modulus for j in range(degree+1)]
        del extended
    result = fmpz(1)
    for value in values[:degree]:
        result = result * value % modulus
    return int(result)


def mixed_product(modulus, base, width, height):
    """Product of z^(2^i) - z^(2^width * modulus^j) over the stated rectangle."""
    if width < 1 or height < 1:
        raise ValueError('both rectangle bounds must be positive')
    ring = fmpz_mod_poly_ctx(modulus)
    n = gmpy2.mpz(modulus)
    x = gmpy2.mpz(base)
    samples = []
    for i in range(2*width+1):
        samples.append(fmpz(int(x)))
        if i == width:
            middle = x
        x = x*x % n

    factors = []
    y = middle
    for _ in range(height):
        y = gmpy2.powmod(y, n, n)
        factors.append(ring([-int(y), 1]))
    while len(factors) > 1:
        pairs = [factors[i]*factors[i+1] for i in range(0, len(factors)-1, 2)]
        if len(factors) % 2:
            pairs.append(factors[-1])
        factors = pairs

    result = fmpz(1)
    polynomial = factors[0]
    for j in range(0, len(samples), height):
        for value in polynomial.multipoint_evaluate(samples[j:j+height]):
            result = result * int(value) % modulus
    return int(result)


def positive_controls():
    # The two bounds on i are both attained. In the groups of orders
    # 11 and 29, respectively, p*r is 2^3 and 2^(-3).
    for p, r, sign in ((23, 107, 1), (59, 359, -1)):
        n = p*r
        q = (p-1)//2
        if n % q != pow(2, sign*3, q):
            raise ArithmeticError('incorrect planted mixed relation')
        for width, expected in ((2, 1), (3, p)):
            reference = 1
            for i in range(2*width+1):
                reference *= pow(4, 2**i, n) - pow(4, 2**width*n, n)
            if mixed_product(n, 4, width, 1) != reference % n or gcd(n, reference) != expected:
                raise ArithmeticError('failed to recover planted mixed-relation factor')

    start = WHEEL
    p = 1 + STEP*4987
    n = p * (2**61-1)
    direct = 1
    for q in range(start+1, start+WHEEL*CLASSES*4+1):
        candidate = 1 + STEP*q
        if q % 4 == 3 and gcd(q, WHEEL//4) == 1 and gcd(candidate, WHEEL//4) == 1:
            direct = direct * candidate % n
    for method in ('newton', 'lagrange'):
        if prime_pair_product(n, start, 1, method) != direct or gcd(direct, n) != p:
            raise ArithmeticError('failed prime-pair interval control')


def segmented_pair_product(modulus, start, end, cutoff):
    """Sieve both prime candidates and multiply every remaining 1+2458*q."""
    primes = [r for r in range(3, cutoff+1, 2)
              if all(r % k for k in range(3, isqrt(r)+1, 2))]
    # In the progression q=x+4j, remove q=0 and q=-1/2458 modulo r.
    sieve = [(r, pow(4, -1, r), (0, -pow(STEP, -1, r)) if STEP % r else (0,)) for r in primes]
    first = start+1+(3-start-1) % 4
    slots = (end-first)//4+1
    count, product = 0, 1
    for offset in range(0, slots, 1 << 19):
        size = min(1 << 19, slots-offset)
        flags = bytearray(b'\x01')*size
        x = first+4*offset
        for r, inverse, residues in sieve:
            for a in residues:
                j = (a-x)*inverse % r
                if j < size:
                    flags[j::r] = bytes((size-1-j)//r+1)
        j = flags.find(b'\x01')
        while j >= 0:
            product = product*(1+STEP*(x+4*j)) % modulus
            count += 1
            j = flags.find(b'\x01', j+1)
    return slots, count, product


def verify_extension(extension, start, nine_window_floor, replay):
    control = 1+STEP*4987
    small_modulus = control*(2**61-1)
    value = segmented_pair_product(small_modulus, 4620, 6000, 101)
    if gcd(value[2], small_modulus) != control:
        raise ArithmeticError('segmented prime-pair sieve misses a planted factor')
    direct = extension['segmented_interval']
    residue = int(direct['residue'])
    if (direct['start'] != start or direct['end'] != start+10**9 or direct['cutoff'] != 8191
            or direct['slots'] != 250000000 or direct['survivors'] != 2560394
            or not 0 < residue < COFACTOR or gcd(residue, COFACTOR) != 1):
        raise ArithmeticError('incorrect segmented interval')
    if replay and segmented_pair_product(COFACTOR, start, direct['end'], direct['cutoff']) != (
            direct['slots'], direct['survivors'], residue):
        raise ArithmeticError('segmented interval replay differs')
    start = direct['end']
    for depth, row in zip(range(9, 14), extension['interval_products'], strict=True):
        length = WHEEL*CLASSES*4**depth
        residue = int(row['residue'])
        if (row['start'] != start or row['end'] != start+length or row['doublings'] != depth
                or not 0 < residue < COFACTOR or gcd(residue, COFACTOR) != 1
                or len(wheel_offsets(start)) != CLASSES):
            raise ArithmeticError('incorrect additional interpolated interval')
        # Alternate interpolation formulae, opposite to those used in discovery.
        method = 'lagrange' if depth % 2 else 'newton'
        if replay and prime_pair_product(COFACTOR, start, depth, method) != residue:
            raise ArithmeticError('additional interpolated interval replay differs')
        start += length
    bound = 1+STEP*start
    if bound != int(extension['floor']) or not bound < min(2**73, 3*nine_window_floor-2):
        raise ArithmeticError('extension exceeds the justified t=1 range')
    return bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--replay-extension', action='store_true', help='recompute just the six later intervals')
    args = parser.parse_args()
    receipt = json.loads(DATA.read_text())
    floor = verify_archive()
    start, remainder = divmod(floor-1, STEP)
    if remainder or int(receipt['previous_floor']) != floor:
        raise ArithmeticError('incorrect initial nine-window bound')
    check_secondary(json.loads(SECONDARY_DATA.read_text()), False)
    positive_controls()
    length = WHEEL * CLASSES * 4**DOUBLINGS
    rows = receipt['interval_products']
    if len(rows) != 2:
        raise ArithmeticError('expected two consecutive intervals')
    for row, method in zip(rows, ('lagrange', 'newton'), strict=True):
        value = int(row['residue'])
        if (row['start'] != start or row['end'] != start+length or
                row['doublings'] != DOUBLINGS or not 0 < value < COFACTOR or
                gcd(value, COFACTOR) != 1 or len(wheel_offsets(start)) != CLASSES):
            raise ArithmeticError('incorrect prime-pair receipt')
        if args.replay and prime_pair_product(COFACTOR, start, DOUBLINGS, method) != value:
            raise ArithmeticError('recomputed prime-pair product differs')
        start += length
    bound = 1 + STEP*start
    if bound != int(receipt['floor']) or not floor < bound < min(2**73, 3*floor-2):
        raise ArithmeticError('the interval exceeds the range in which the coefficient is one')

    bound = verify_extension(receipt['extension'], start, floor, args.replay or args.replay_extension)

    box = receipt['mixed_product']
    value = int(box['residue'])
    z = later_base(10**15)
    if ((box['width'], box['height']) != (I, J) or not 0 < value < COFACTOR or
            gcd(z*(z-1)*value, COFACTOR) != 1):
        raise ArithmeticError('incorrect mixed-order receipt')
    if args.replay and mixed_product(COFACTOR, z, I, J) != value:
        raise ArithmeticError('recomputed mixed-order product differs')
    failure_bound = Fraction(12, bound) + Fraction(bound**12, COFACTOR)
    if (failure_bound >= Fraction(3912, 10**23)
            or 319572*failure_bound >= Fraction(12501, 10**18)):
        raise ArithmeticError('incorrect conditional uniform-element bound')
    print(f'Every prime divisor of C exceeds {bound}.')
    print(f'For each p=1+2458*t*q dividing C below 2^73, the subgroup '
          f'generated by 2 and C/p modulo q has at least {(I+1)*(J+1)} elements.')


if __name__ == '__main__':
    main()
