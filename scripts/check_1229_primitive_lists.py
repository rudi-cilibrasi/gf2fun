"""Verify the primitive-list estimates and two more order intervals.

Use --interval BACKEND to replay both searches with their controls.
Compile the backend as in check_1229_order_interval_relations.py.
"""
import argparse
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

from check_1229_four_powers import FIELD, KNOWN, P, Q, bound, slope_count
from check_1229_order_clusters import C, J, STEP, TAPS, additive, run
from check_degree_1229 import PRIMES, check_known_order
from check_factor_base import irreducible, modulus

NEW = [(77, 646, 861), (136, 683, 819)]
MARKED = 502212296816697928581121
A, D, T, B = F(15, 100), F(79, 100), F(55, 1000), F(4, 100)


def sqrt_up(x):
    unit = 10**80
    y = F(isqrt(int(x*unit**2))+1, unit)
    assert y*y > x
    return y


def lists(m, slopes, packs, bits):
    v = slope_count(m)
    e = sqrt_up((F(2*FIELD, m*m)+3*(isqrt(FIELD)+1))/v)
    loss = P**2*((F(1, m)+F(15, J)+16*sqrt_up(e))**2/D**2
                 + e/T**2 + 15*(e+F(1, J))/B)
    assert loss < {694: F(840, 1000), 715: F(14, 10000), 729: F(14, 1000000)}[slopes]
    assert (1-loss)*v > 2**slopes
    assert m > 61*P*(P-1)*2**packs
    # Check a per-1000-row bound, then use the remaining rows individually.
    base = A*m/P
    blocks, rest = divmod(P-1, 1000)
    k = (int(base**1000)).bit_length()-1
    assert blocks*k + rest*(int(base).bit_length()-1)-4 >= bits
    print("Loss at most", float(loss), "exponents", slopes, packs, bits)


def intervals(backend):
    blocks = (1 << 30)//184320
    width = 4*3*5*7*11*13*17*blocks
    end = 1+STEP*width*2**35
    assert blocks*184320 == 1073664000 and width == 5947441500
    assert end == 502298528323706290176001 and gcd(C, end) == 1
    assert end > MARKED > C//(J+1)**12 and KNOWN*MARKED > 2**365
    additive(KNOWN*MARKED)
    taps = TAPS+NEW
    assert len(set(taps+[tuple(1229-i for i in reversed(t)) for t in taps])) == 12
    for t in NEW:
        f = modulus(1229, t)
        assert irreducible(f)
        check_known_order(f)
        if backend:
            for mode in ("control", "wheel-control"):
                run(backend, t, 20, 21, mode)
            run(backend, t, 30, 35, "wheel")
    if not backend:
        print("Use --interval to repeat the two searches.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    args = parser.parse_args()
    assert PRIMES[:2] == (P, Q) == (36871, 46703)
    assert len(PRIMES) == 4 and min(PRIMES[2:]) > J and (J+1)**14 > C
    assert bound(P) < bound(Q) < KNOWN*J
    assert 17*2168 < P-1
    for i in (1, P-1):
        assert D*sqrt_up(F(1, i))+F(i, Q)+T < 1-A
    assert B/(2*A*A) == F(8, 9) and 1/(61*A) < F(1, 9)
    lists(bound(P), 694, 312, 12216000)
    lists(KNOWN*J, 715, 322, 12556000)
    lists(KNOWN*MARKED, 729, 328, 12804000)
    intervals(args.interval)
