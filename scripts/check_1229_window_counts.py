"""Count protected rotations by averaging over the balanced multipliers."""
import json
from pathlib import Path

import check_1229_five_deletions as five
import check_1229_four_consecutive as four
from check_1229_four_consecutive import J, N, PRIMES, known, moments, potential, require

FILE = Path(__file__).resolve().parents[1]/'data/degree-1229-window-counts.json'
OFFSETS = (0, 1, 3, 5, 6)


def safe(d):
    return not any(d[i] for i in OFFSETS) and (d[2], d[4]) != (-1, 1)


def count(record, grid, allowed, t, penalty, upper, bound):
    a, lam, u = record
    require(all(type(x) is int for x in a+[lam]+u), 'nonintegral entry')
    potential(a, lam, u, grid=grid, target=t, allowed=allowed)
    potential(a, lam, u, grid=grid, target=t-penalty, allowed=lambda _: False)
    v, fourth = moments(a)
    require(upper**2 > v and
            159*(upper**2-v)**2 > 10**6*(fourth-v*v) > 0, 'conditional mean')
    require(159*J*(2*N*t-upper) > 4*N*penalty*10**6*bound, 'pair count')
    print('More than', bound, 'unordered pairs')


def main():
    require(J > 10**7, 'density rounding')
    low, old = json.loads(five.FILE.read_text())
    five.check(low, 201, 3072, 975000, lambda _: False, 23)
    count(json.loads(four.FILE.read_text()), 3072, None,
          966000, 60000000, 1688700000, 224*10**13)
    count(old, 6144, five.safe, 986000, 35000000, 2412100000, 64*10**12)
    count(json.loads(FILE.read_text()), 6144, safe,
          986000, 37000000, 2167310000, 136*10**13)
    for p, j in zip(PRIMES, (1, 11, 3, 1), strict=True):
        known(p, j, OFFSETS)


if __name__ == '__main__':
    main()
