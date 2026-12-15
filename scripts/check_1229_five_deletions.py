"""Rank 198 after deleting Frobenius indices 0, 2, 3, 4, 5 up to rotation."""
import json
from pathlib import Path

from check_1229_four_consecutive import J, N, PRIMES, known, moments, potential, require

FILE = Path(__file__).resolve().parents[1]/'data/degree-1229-five-deletions.json'
OFFSETS = (0, 1, 2, 3, 5)  # descending exponent order


def safe(d):
    return not any(d[i] for i in OFFSETS) and (d[4], d[6]) != (-1, 1)


def check(record, cap, grid, target, allowed, cost):
    a, lam, u = record
    require(all(type(x) is int for x in a+[lam]+u), 'nonintegral entry')
    potential(a, lam, u, cap=cap, grid=grid, target=target, allowed=allowed)
    v, fourth = moments(a)
    t = 2*N*target
    print('Tail', (fourth-v*v)/(t*t-v)**2)
    require(t*t > v and 0 < (fourth-v*v)*10**7 < cost*(t*t-v)**2, 'tail bound')


def main():
    low, pattern = json.loads(FILE.read_text())
    check(low, 201, 3072, 975000, lambda _: False, 23)
    check(pattern, 396, 6144, 986000, safe, 1560)
    require((1614-23)*J-10**7 > 2*10**7*483*10**15, "undeleted count")
    require((1614-23-1560)*J-10**7 > 2*N*10**7*7*10**12, 'count')
    for p, j in zip(PRIMES, (1, 11, 3, 1), strict=True):
        known(p, j, OFFSETS)


if __name__ == '__main__':
    main()
