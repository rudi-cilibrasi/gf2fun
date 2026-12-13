"""Replay the twenty orders in cofactor-list.tex using the published large primes.

Requires python-flint. Optionally pass --backend PATH to use a compiled
check_large_cofactor_pentanomials.cpp and --jobs N for concurrent NTL runs.
"""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from math import prod
from pathlib import Path

from flint import fmpz

from check_large_cofactor_pentanomials import TABLE, check, powers, require

# PrimePages list 49, in descending order of cofactor size.
SNAPSHOT = (221509, 216317, 175631, 174533, 173867, 157457, 151013, 136883,
            132929, 130439, 106391, 105269, 87691, 86371, 86137, 84211,
            82939, 78737, 64381, 63703)

# Earlier sections cited in cofactor-list.tex give the supports and all
# factors except the published prime P, recovered here by exact division.
EARLIER = {
    63703: ([10, 13, 24], [42808417]),
    64381: ([26, 54, 58], [50270784325700713, 1412688117349577441,
                           257013592408510602566503077077026034209]),
    84211: ([17, 44, 52], [1347377, 31358793176711980763958121,
                           3314641676042347824169591561]),
    105269: ([20, 48, 62], [308568703561, 44450301591671, 36340288035156065237111970871,
                            304727251426107823036749303510161]),
    82939: ([14, 21, 26], [867140681119, 1018662740943783967]),
    86371: ([29, 51, 56], [41681512921035887]),
    87691: ([2, 27, 43], [500982892169, 1610747697738457]),
    173867: ([73, 76, 77], [52536637502689]),
    221509: ([13, 21, 74], [292391881]),
}


def verify(n, table, backend):
    if n in EARLIER:
        taps, factors = EARLIER[n]
        order = (1 << n) - 1
        large, remainder = divmod(order, prod(factors))
        require(not remainder and large > max(factors) and all(fmpz(p).is_prime() for p in factors),
                f'invalid factors for {n}')
        primes = [1, *factors, large]
        for p, x in zip(primes, powers(n, taps, order, primes, backend), strict=True):
            require((x == 1) == (p == 1), f'incorrect order in degree {n}')
        print(f'Degree {n} with taps {taps} passed all order tests.', flush=True)
    else:
        record = table[str(n)]
        taps = record['taps']
        check(n, record, None, backend)
    a, b, c = taps
    require(0 < a < b < c <= (132 if n == 216317 else 95), f'invalid support for {n}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    require(len(SNAPSHOT) == len(set(SNAPSHOT)) == 20, 'invalid snapshot')
    records = json.loads(TABLE.read_text())
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda n: verify(n, records, args.backend), SNAPSHOT))
    print('All twenty orders and support bounds passed.')
