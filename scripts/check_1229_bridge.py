"""Verify merged complete order windows up to the degree-1229 bridge."""
import argparse
import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path

import gmpy2

from check_1229_one_prime import A0, R, residue_bounds
from check_1229_twelve import (
    C, DATA, FULL, KNOWN, STEP, U as OLD_U, V, check_full, prefixes, read, require,
)
from check_1229_semismooth import run_window
from check_1229_cube_period import signed_orders
from check_1229_staged_return import OLD
from check_1229_return_overlap import E

CERT = DATA/'degree-1229-bridge.json.gz'
U = 962327981153430580
J = 1+STEP*V


def bounds():
    residue_bounds()
    S = STEP*signed_orders()
    require(S == STEP*A0*prod(R) and gcd(C, S) == 1, 'known orders')
    require(E == 11204252462017780 and E > 81*10**14, 'stripped bound')
    require(J == 6998453301225782815729 and J < 2**73 and 3*U > V, 'new floor')
    require((KNOWN*J)**1000 > 2**359045 and (KNOWN*J**2)**1000 > 2**431612, 'orders')
    require((KNOWN*C)**1000 < 2**430758*J**11000 and J**13 > C, 'single factor')
    require((S*U**2)**1000 > 2**368581 and (S*U*E)**1000 > 2**362157, 'periods')
    F = STEP*R[0]*E
    threshold = 1+STEP*19300000000**2
    require(threshold**12 > C and threshold < F, 'least prime')
    small = lcm(*range(1, 3843))
    upper = U**2//E**2
    require(upper == 7377 < 227**2 and U//E == 85 and
            all(small % (A0*i) == 0 for i in range(1, 227)), 'short multipliers')
    require(gcd((C-1)//STEP, A0*lcm(*range(1, upper+1))) == 955587 and
            small % 955587 == 0, 'common power')
    require(2**76//(STEP*E) == 2743 and U < 19300000000**2 and STEP*E > 2**64,
            'smallest order')
    require(F**2*J**10 > C and F*2**(76*11) > C and STEP*E**2 > F,
            'unique exceptional prime')
    require(int(gmpy2.iroot(C//F, 11)[0])//STEP == 25289687672986768186, 'common order')
    require(2**11*C < F*(STEP*U)**12, 'digit reconstruction')
    budget = C//(F*(STEP*U)**11)
    require(budget == 4128800256996167 and budget//8131356979200 == 507,
            'new multiplier budget')
    require(508*R[0] < R[1], 'exceptional multiplier')
    require(F*(STEP*V)**11*3138418483200 > C and
            F*(STEP*2*OLD_U)**11*8131356979200 > C, 'old search applies')
    require(25289687672986768186 < J, 'prime power lifting')


def verify(args):
    prefixes(argparse.Namespace(replay=False))
    base = pow(3, STEP*lcm(*range(1, 3843)), C)
    with gzip.open(OLD) as stream:
        partial = json.load(stream)['windows'][11]
    with gzip.open(CERT) as stream:
        row = json.load(stream)
    lo, hi = FULL[11:13]
    end = check_full(row, base, lo, hi, OLD_U)
    require(end == 952214523746183916 and row['effective'] == partial['effective']
            and row['count'] == 88 and len(partial['selected']) == 33
            and all(row['products'][j-1] == v for j, v in partial['selected']),
            'old and new selections')
    bridge = read('order-358182')['windows'][4]
    require(check_full(bridge, base, *FULL[12:14], end) == U, 'complete bridge')
    if args.replay:
        require(run_window(args, 'full11', lo, hi, base, 12500) == row, 'replay')
    bounds()
    print('Complete coverage through', U, 'and prime bound', J)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(transcripts=None, maxmem=None)
    verify(parser.parse_args())
