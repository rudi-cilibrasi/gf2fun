"""Verify the 32 simultaneous rational-image order conditions at weight 295.

The optional --replay-heavy flag also reruns the original adaptive heavy-tail
sieve, whose published bounds apply verbatim for the same coefficient score.
"""
import argparse
from fractions import Fraction as Q
import json
from math import comb, gcd, isqrt
from pathlib import Path

from check_1229_weight_295 import (
    DATA as BASE, D, N, ORDER, POLYS, U, check as replay_heavy, krawtchouk_row,
)

DATA = BASE.with_name('degree-1229-weight-295-primitive-space.json')
PRIMES = (36871, 46703, 10543179280661916121033,
          9536289355314392579996071515160583098298616686033085857)
FLOOR = 226198321198506413101
MAPS = 32


def verify():
    old = json.loads(BASE.read_text())
    data = json.loads(DATA.read_text())
    assert data['scale_bits'] == old['scale_bits']
    scale = 1 << old['scale_bits']
    field, small = old['field'], data['small_prime_majorant']
    cap = data['large_prime_cap']
    assert field[0] == scale and small[0] > 0 and cap > 0
    qcof = ORDER
    for p in PRIMES:
        qcof, rem = divmod(qcof, p)
        assert not rem and gcd(qcof, p) == 1
    assert (FLOOR+1)**14 > qcof and min(PRIMES) > 64
    # Group sums before applying the factor 2^(-D) to the polynomial law.
    low_error, high_error, field_values = 0, 0, []
    for i in range(D+1):
        row = krawtchouk_row(D, i, max(len(field), len(small))-1)
        f = sum(a*k for a,k in zip(field, row))
        v = sum(a*k for a,k in zip(small, row))
        weight = comb(D,i)
        low_error += weight*(max(0,max(0,f)-v) + (2*MAPS-1)*max(0,-v))
        high_error += weight*max(0,f-scale*cap)
        field_values.append(f)
    # At fixed middle bits the remaining 196 bits make divisibility by
    # every odd modulus of degree <=196 uniform. G_98 >= 1+98/2 = 50.
    short = POLYS*Q(1,50*scale*(1 << D))
    norm = Q(sum(comb(D,j)*abs(v) for j,v in enumerate(small)),scale)
    first = sum(Q(1,p) for p in PRIMES[:2])
    other = sum(Q(1,p) for p in PRIMES[2:]) + Q(13,FLOOR)
    # Exact outward constants from the original heavy-tail proof.
    before_removal = 1 - Q(150469+774845+1972,10**6) - Q(1,10**9)
    for title, extra, minimum, polynomial_cap, exponent in (
        ('rational functions of height at most 32',65,Q(1,1000),9 << 46,643),
        ('the six-dimensional Frobenius span',33,Q(2,1000),14 << 45,644),
    ):
        E = Q((1 << D)*(1+isqrt(ORDER))*(2*D+extra),ORDER)
        small_loss = MAPS*(Q(small[0],scale)*first+2*E*norm) + short*low_error
        large_loss = MAPS*cap*(other+15*E) + short*high_error
        score = before_removal-small_loss-large_loss
        assert score > minimum
        excess = 0
        for i, f in enumerate(field_values):
            light = sum(comb(U,y) for y in range(1-i%2,min(U,293-i)+1,2))
            excess += comb(D,i)*light*max(0, f-scale*polynomial_cap)
        count = (minimum*ORDER/(N*(1 << D))-Q(excess,scale))/polynomial_cap
        assert count > 2**exponent and 2*count-(1 << U) > 2**(exponent+1)
        print(f'{title}: score > {float(minimum):g} ({float(score):.9f}); '
              f'more than 2^{exponent} polynomials at each end and 2^{exponent+1} jointly.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay-heavy', action='store_true')
    args = parser.parse_args()
    if args.replay_heavy:
        replay_heavy()
    verify()
