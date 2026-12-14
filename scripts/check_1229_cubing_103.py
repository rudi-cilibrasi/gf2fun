"""Check the degree-1229 cubing restriction and group counts.

Use --replay with GMP-ECM 7.0.5 to regenerate the three new windows.
"""
import argparse
import gzip
import json
from math import gcd, lcm, prod

from flint import fmpz

from check_1229_order_358182 import ALL_END, FULL, OLD
from check_1229_order_clusters import C, CUT, E, J, KNOWN, STEP, V, insert, signed_orders
from check_1229_selective_floor import check_full
from check_1229_semismooth import later_base, maximal_power, run_window
from check_1229_shapes_76 import QFACTORS

DATA = OLD.with_name('degree-1229-cubing-103.json.gz')
U = 726014524675958736
R = min(QFACTORS)


def windows(args):
    with gzip.open(OLD) as stream:
        earlier = json.load(stream)['windows']
    with gzip.open(DATA) as stream:
        fourth, fifth, extra = json.load(stream)
    base = later_base(10**15)
    end = ALL_END
    for i, row in enumerate((fourth, fifth), 4):
        lo, hi = FULL[i:i+2]
        end = check_full(row, base, lo, hi, end)
        assert row['count'] == 88 and row['effective'] == earlier[i]['effective']
        assert all(row['products'][j-1] == v for j, v in earlier[i]['selected'])
        if args.replay:
            assert run_window(args, f'full{i}', lo, hi, base, 12500) == row
    assert end == U
    lo, hi = 156*10**12, 366*10**12
    square = pow(base, 1987, C)
    assert lo < E and 1987*hi > U
    assert extra["count"] == 35 and check_full(extra, square, lo, hi, E) >= hi
    if args.replay:
        assert run_window(args, 'square', lo, hi, square, 1250) == extra
    print('Uniform endpoint', end, 'extra products', extra['count'], extra['effective'])


def stripping(a):
    assert all(fmpz(p).is_prime() for p in QFACTORS)
    assert a == prod(QFACTORS)*16*3*5*7*19*227*1987
    small = lcm(*range(1, 62), 227, 1987)
    assert small == lcm(a//prod(QFACTORS), *range(1, 62))
    for start, cap, limit in ((E, 4652, 2955727), (405344966936976, 1791, 307395),
                              (81*10**14, 89, 3842)):
        assert U//start == cap
        for p in range(2, max(1987, cap)+1):
            if not fmpz(p).is_prime():
                continue
            power = gcd(small, p**20)*(maximal_power(p, cap) if p <= cap else 1)
            if power > limit:
                assert p == 1987 and limit == 2955727 and power == p*p
    assert U//E < 3*1987 and STEP*R*E > 2**103
    assert STEP*a*U > 19*2**304 and STEP*a*U > 2**308
    assert KNOWN*STEP*R*E > 46703*2**374 and KNOWN*STEP*R*E > 2**389
    floor = STEP*R*E
    assert C % R == 18706451992720 and floor**8*STEP*sorted(QFACTORS)[1]*E > C
    assert E**2 > U and E > 4652 and (J+1)**14 > C
    for n, limit in enumerate((7, 4, 2, 0), 10):
        assert floor > J+1 and floor**(limit+1)*(J+1)**(n-limit-1) > C
    print('Checked the 1987 exception, period and order inequalities')


def groups(a):
    assert V < 3*U and J == 1+STEP*V
    assert (CUT-1)//STEP//(U+1) == 42
    assert (J+1)**11*CUT**2 > C
    table = {}
    for r in range(1, 60):
        if gcd(r, 60) != 1:
            continue
        lower = U if r % 15 in (8, 11, 13, 14) else V
        group = {(0, 1): 1}
        for t in range(1, 43):
            p = 1+STEP*t*r
            if p % 8 not in (1, 7) or gcd(p, 15) != 1:
                continue
            for (n, x), v in list(group.items()):
                if n < 13:
                    insert(group, (n+1, x*p % 120), v*(1+STEP*t*lower))
        for key, v in group.items():
            if key[0]:
                insert(table, key, v)
    states = {(0, 1): 1}
    for h in range(1, 9):
        nxt = {}
        for (n, r), b in states.items():
            for (k, s), c in table.items():
                if n+k <= 13:
                    insert(nxt, (n+k, r*s % 120), b*c)
        states = nxt
        for (n, r), value in states.items():
            if n == 12:
                assert 2*value*CUT > 3*C
            if h <= 6 and n == 13 and r == C % 120:
                assert 3*value > 5*C
    assert STEP*a*U**7 > 2**664 and STEP*a*U**9 > 2**783
    print('At least seven groups, or nine with an exceptional prime')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    a = signed_orders()
    stripping(a)
    groups(a)
    windows(args)
