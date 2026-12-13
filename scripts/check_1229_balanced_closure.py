"""Fourth moments for the degree-1229 signed relation and translate tests."""

import argparse
from math import gcd
from fractions import Fraction as Q

from flint import acb, arb, ctx, fmpz

from check_1229_collision_ranks import (
    check_frequencies, check_step_function, derivative_product, sqrt_upper,
)
from check_degree_1229 import COFACTOR, N

SCALE = 10**10
HARMONICS = range(1, 32, 2)
PRODUCT = 27695608872572621149656637216299621484097505144182851442481191702715390231274240941334172581539369242464561640273319245187694840433293210551501503116743347133312653749508439256802688851163129042478598665995127673428693931952088101515554405605575385761333576572776618870317013167742705


def magnitudes(cells):
    """Round the absolute Fourier coefficients up, with rigorous balls."""
    result = {}
    for k in HARMONICS:
        w = acb(0, 2*k*arb.pi())
        z = (w/(2*len(cells))).exp()
        c = abs(2*(z-1)*sum(v*z**j for j, v in enumerate(cells))/(12*w))
        upper = int(float(SCALE*c))+1
        assert SCALE*c < upper and (upper == 1 or upper-1 < SCALE*c)
        result[k] = upper
    return result


def fourth_moments(replay):
    ctx.prec = 160
    bands = [magnitudes(row) for row in (
        [4]*4 + [0]*4 + [-4]*4, [1,1,7,7,9,9,9,21,-1,-1,-1,-1])]
    tags = {}
    modulus = fmpz(COFACTOR)

    def add(value, a, b, count):
        tag = int(pow(fmpz(value), 2*N, modulus))
        if tag not in tags:
            tags[tag] = [0, 0]
        for i, band in enumerate(bands):
            tags[tag][i] += count*band[a]*band[b]

    # For different shifts orient the shorter arc, accounting for both
    # orderings. At the same shift keep ordered pairs. Overall negation
    # supplies the other half of each signed rotation class.
    for a in HARMONICS:
        for b in HARMONICS:
            for sign in (-1, 1):
                if a+sign*b:
                    add(a+sign*b, a, b, 1)
                for d in range(1, (N+1)//2):
                    add(a+sign*(b << d), a, b, 2)
    assert len(tags) == 311824 and gcd(PRODUCT, COFACTOR) == 1
    assert all(gcd(t, COFACTOR) == 1 for t in tags)
    if replay:
        assert derivative_product(sorted(tags), COFACTOR) == PRODUCT
    for i, band in enumerate(bands):
        lo = 2*N*sum((x-1)**2 for x in band.values())
        hi = 2*N*sum(x*x for x in band.values())
        fourth = hi**2 + 2*N*sum(row[i]**2 for row in tags.values())
        lower, upper, moment = [(9020, 9021, 24770), (54061, 54062, 933632)][i]
        assert lower*SCALE**2 < 100*lo <= 100*hi < upper*SCALE**2
        assert fourth < moment*SCALE**4
        print(f'Band {i+1}: variance in ({lower/100}, {upper/100}), fourth moment < {moment}')


def check_means():
    B, p = 2**20, 8*10**18
    for energy, height, variation, low, tail, total in (
        (Q(2, 27), Q(1, 3), Q(4, 3), Q(9020, 100), Q(27, 100), Q(122, 100)**2),
        (Q(197, 432), Q(7, 4), Q(7), Q(54061, 100), Q(141, 100), 35),
    ):
        error = sqrt_upper(N*B)*(variation + 7*B*height)/p
        error += N*variation*sqrt_upper(Q(1, 36*B) + Q(3, p))
        assert error < tail and (tail + sqrt_upper(N*energy-low))**2 < total
    c = Q(N, 3)-407
    assert c == Q(8, 3) and 1+Q(N, 12) > 103
    assert 2*Q(N, 27)+c*c < Q(983, 10)
    lower = (Q(902, 10)**2/sqrt_upper(Q(983, 10)*24770) - Q(27, 100)
             - c - Q(4*N, 3*p))/2
    assert 933632 - 1080*Q(54061, 100) + 540**2 < 642000
    upper = 2*(Q(35, 112) + Q(27*642000, 256*75**3)/(1-Q(540, 75**2))**2)
    assert lower > Q(113, 100) and upper < Q(102, 100)
    assert (Q(11*p, 40700)-1)/2 > 10**14
    print('Mean separation exceeds 0.11, giving over 10^14 pairs per prime.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.threads = 6
    check_step_function()
    check_frequencies(args.replay)
    fourth_moments(args.replay)
    check_means()
