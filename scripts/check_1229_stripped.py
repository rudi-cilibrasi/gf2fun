"""Check the degree-1229 divisor bounds using the power-grid archive.

Use --replay to repeat the six large searches with GMP-ECM 7.0.5.
"""
import argparse
from math import comb, gcd, lcm, prod

from check_1229_both_sides import require
from check_1229_floor_70 import END, FLOOR
from check_1229_power_grid import windows
from check_1229_projection_classes import support_table
from check_1229_semismooth import (
    B1, COFACTOR, H, MAX_INDEX, STEP, Y, maximal_power, prime_interval,
)
from check_degree_1229 import KNOWN


def consequences():
    limits = [10**14, 4*10**14, 4120699807673212]
    divisors = [MAX_INDEX//(a+1) for a in (B1, 10**14, 10**15)]
    residuals = [END//(a+1) for a in limits]
    require(divisors == [2955727, 38424, 3842] and residuals == [4998, 1249, 121],
            'wrong exponent cuts')

    def power(r, cut):
        return maximal_power(r, cut) if r <= cut else 1

    factors = [min(power(r, a)//power(r, b) for a, b in zip(divisors, residuals))
               for r in prime_interval(2, divisors[-1])]
    g = prod(factors)
    require(g.bit_length() == 859 and g % lcm(*range(1, 62)) == 0,
            'wrong common exponent')
    require(END < (10**7+1)**3 and END < (Y+1)**2 and END < (10**7+1)*B1
            and H > 4998 and MAX_INDEX > 3842*4998, 'two-prime reduction')
    require(gcd(KNOWN, COFACTOR) == 1 and KNOWN < 2**349 and
            (FLOOR+1)**2 > 1+STEP*END*lcm(*range(1, 49)) > 2**75,
            'composite divisor bound')
    for bits, cap, count in zip(range(71, 76), (1, 3, 7, 15, 30),
                                (1, 2, 5, 11, 22), strict=True):
        require((2**bits-1)//STEP//(END+1) == cap, 'wrong cap')
        possible = [t for t in range(1, cap+1) if t % 4 != 2]
        require(len(possible) == count, 'wrong multiplier count')
        print(f'At {bits} bits, {count} multipliers through {cap}.')
    for h, minimum in [(24, 7), (120, 9), (480, 10)]:
        bound = 1+STEP*h*(END+1)
        require(g % h == 0 and gcd(STEP//2, h) == 1
                and bound < 2**100
                and (FLOOR+1)**(minimum-1)*bound**(14-minimum) > COFACTOR,
                'wrong class bound')
        print(f'At least {minimum} below {bound} if Omega(C)=13, all outside 1 mod {2*h}.')


def transfers():
    m = len(support_table())
    pairs = 13*m*m
    total = pairs + 13*(4*comb(m, 3) + m*m*(m-1)//2)
    require((FLOOR+1)**14 > COFACTOR and END-pairs == 499829372180482965
            and END//(pairs+1) == 376454 and END-total == 4791713849582566,
            'wrong transfer counts')
    print(END-total, 'simultaneous transfer indices guaranteed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None, minus=False)
    args = parser.parse_args()
    windows(args)
    consequences()
    transfers()
