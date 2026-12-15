"""Deterministic order recovery from a common signed return through 2^72.

No upper bound on the return, no extra hypothesis on the factor count.
With --time the worst case still visits 2^72 bases.
"""
import argparse
from fractions import Fraction as F
from math import comb

from check_1229_signed_split import controls, exact_order, field, partition, PRIMES
from check_1229_weighted_split import C, J, SCALE, require, weights

ROWS = [(870, 335, 217, 110, 2458), (943, 364, 237, 119, 9832)]


def bounds():
    require(C < 2**943 and C < J*2**870 and 2**72 < J and C % 8 == 7, "pair sizes")
    count = [1]
    for n in range(1, 9):
        # Choose the block containing the first position.
        count.append(sum(comb(n-1, i-1)*count[n-i] for i in range(2, n+1)))
    require(count[-1] == 715 and 715*16*7 < 2**72, "tuple counts")
    for k, t, a, b, h in ROWS:
        x, u, v = 2**t, 2**a, 2**b
        require(256*u*v == x and 2*u*x > v*v and 2*u*10**16 < x, "scales")
        require(1000*(J-2) > 999*J and min(u, v) > 100, "averaging")
        # Each mean square divided by the square of the endpoint.
        def ratio(m):
            return F((m+1)*(2*m+1), 6*m*m)
        require(ratio(u)*ratio(v)*1000/999 < F(1, 4), "shift cost")
        moment = F(715*2**k, v**4)+50*2**((k+1)//2)
        eighth = F(2*a+4, u*x)*moment*F(1000, 999)**8
        loss = F(1, 2*256**2)+F(1, J)
        smooth = F(weights(72, t), SCALE)
        room = smooth-F(1, h-1)-loss
        require(room > 0 and room**8 > eighth and room > F(1, 10**8), "index")
        print(k, t, "index below", h, "smooth lower bound", smooth)
    margin = F(weights(72, 500), SCALE)-F(1, J)
    require(margin > 0 and (margin*2**500)**2 > C, "square projection")


def recover(taps, m):
    require(m > 0, "positive time")
    x, f = field(taps)
    factors, last = partition(C, m, 2**72)
    print("Last base", last)
    return exact_order(x, f, list(PRIMES)+factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int)
    parser.add_argument("--taps", type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    bounds()
    controls()
    if args.time is not None:
        print("Verified order", recover(tuple(args.taps), args.time))
