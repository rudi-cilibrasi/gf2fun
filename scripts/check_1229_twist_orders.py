"""Verify the residual prime floors and order counts for 3510 norm lifts.

--replay regenerates the three GMP-ECM 7.0.5 windows. The six underlying
field computations have a separate replay in check_1229_quartic_norm_units.
"""
import argparse
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path

import gmpy2
from flint import fmpz

import check_1229_semismooth as mod
from check_1229_bridge import C, DATA, J, KNOWN, require
from check_1229_selective_floor import check_full
from check_degree_1229 import N, check_known_order
from check_1229_arbitrary_return import field

CERT = DATA/'degree-1229-twist-orders.json'
Q = 2**N
H = 2**21
B = H*H
D = 585


def pieces():
    center, shift = Q*Q+Q+1, 2**615*(Q+1)
    require((center-shift)*(center+shift) == Q**4-Q*Q+1, 'twelfth split')
    return [(Q*Q-Q+1, (3, 147481, 15626381340863044838842129993), 6),
            (center-shift, (13, 753917761, 5282517249173664529, 89371507939808928744006664501), 12),
            (center+shift, (103237,), 12)]


def verify(args):
    rows = json.loads(CERT.read_text())
    e = prod(gmpy2.primorial(min(H, int(gmpy2.iroot(B, k)[0]))) for k in range(1, 43))
    require(N == 1229 and B == 2**42 and len(rows) == 3, 'parameters')
    saved = mod.COFACTOR
    remaining = []
    bound = KNOWN*J*(Q+1)*(Q*Q+1)
    try:
        for i, (value, primes, d) in enumerate(pieces()):
            n, rem = divmod(value, prod(primes))
            require(not rem and all(fmpz(p).is_prime() for p in primes)
                    and gcd(n, prod(primes)*d*N*3) == 1, 'residual')
            require(gcd(n, prod(remaining)) == 1, 'coprimality')
            remaining.append(n)
            z = int(gmpy2.powmod(3, e*N*d, n))
            mod.COFACTOR = n
            row = rows[i]
            require(check_full(row, z, H, B, H) >= B and
                    max(mod.wheel_primes(row['wheel'])) < H, 'range')
            print(i, n.bit_length(), row['effective'], row['wheel'], row['count'], flush=True)
            if args.replay:
                require(mod.run_window(args, f'w{i}', H, B, z, 1500) == row, 'replay')
            bound *= prod(primes)*(1+d*N*B)
    finally:
        mod.COFACTOR = saved
    require(bound > D*2**4524 and bound > 2**4533, 'order bounds')
    width = 1021020*((1 << 29)//184320)
    floor = 1+2*N*width*2**32
    require(width == 2973210240 and width//1021020*184320 == 536739840
            and floor == 31388268551043620536321 and gcd(floor, C) == 1
            and (KNOWN*floor)**1000 > 2**361210 and bound*floor > J*2**4535,
            'first fibre interval')
    require((Q**12-1) % 4095 == 0 and (Q**12-1)//4095 % 4095 == N
            and gcd(N, 4095) == 1 and 4095 == 7*D, 'constant parts')
    require(gcd((Q+1)*(Q*Q+1), D) == 15 and gcd((Q+1)*(Q*Q+1)//15, D) == 1,
            'quartic constants')
    require(gcd(103237, D) == 1 and pow(2, 12*N, 103237) == 1 and
            all(pow(2, 12*N//p, 103237) != 1 for p in (2, 3, N)), 'full degree')
    rows = json.loads((DATA/'degree-1229-quartic-norm-units.json').read_text())['fibres']
    taps = {tuple(r['taps']) for r in rows}
    require(len(rows) == len(taps) == 6 and len(taps)*D == 3510, 'distinct fibres')
    for triple in sorted(taps):
        _, f = field(triple)
        check_known_order(f)
    counts = Counter(D//gcd(D, N*i) for i in range(D))
    require(len(counts) == 12 and counts[D] == 288, 'orders')
    norm = 1+Q**4+Q**8
    require(all(d//gcd(d, norm) == gcd(15, d//gcd(3, d)) for d in counts),
            'constant projection')
    require(sum(c for d, c in counts.items() if d % 45 == 0) == 312, 'full projection')
    print('Order multipliers per fibre', sorted(counts.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(maxmem=None, transcripts=None)
    verify(parser.parse_args())
