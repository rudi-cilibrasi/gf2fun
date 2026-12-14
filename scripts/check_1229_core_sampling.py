"""Count generating sets extending specified cores of the 3200 period masks."""
import argparse
import gzip
import json
from math import comb
from pathlib import Path

from check_1229_pair_omissions import FLOOR, PRIOR, audit, audit_pairs, generators, require
from check_1229_semismooth import COFACTOR

# Total size, additional fixed masks, minimum two-prime union, lower bound in millionths.
CASES = (
    (800, 284, 5, 16),
    (1000, 284, 5, 486),
    (1200, 684, 9, 5842),
    (1400, 822, 11, 60271),
    (1600, 822, 11, 259540),
    (2000, 684, 9, 506396),
    (2350, 593, 7, 664247),
    (2600, 284, 5, 777336),
    (2880, 284, 5, 888696),
    (3000, 134, 4, 931675),
)


def disjoint(n, h, a, b):
    """Hit one a-set and twelve b-sets in a uniform h-subset."""
    require(1 <= a <= b and a+12*b <= n and 0 <= h <= n, "invalid count")
    return sum((-1)**i * comb(12, i) * (comb(n-i*b, h) - comb(n-i*b-a, h))
               for i in range(13))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, choices=[row[0] for row in CASES], default=1600)
    parser.add_argument("--core", type=Path, help="write fixed masks in increasing order")
    parser.add_argument("--pool", type=Path, help="write optional masks in increasing order")
    args = parser.parse_args()
    with gzip.open(PRIOR) as stream:
        audit(json.load(stream)["windows"])
    require(FLOOR**14 > COFACTOR, "prime count")
    inputs, _, rows, covered = generators()
    support, price, excess, penalty = audit_pairs(inputs, rows, covered)
    require(min(price.values()) >= 0, "negative price")
    cost = {i: sum(price[x] for x in support[i]) for i in inputs-{2}}
    order = sorted(cost, key=lambda i: (-cost[i], i))
    for size, k, r, lower in CASES:
        loss = sum(cost[i] for i in order[k:k+r-1])
        require((excess-loss)*FLOOR**2 > penalty, "two-prime exclusion")
        n, h = len(order)-k, size-k-1
        good, a = min((disjoint(n, h, j, max(j, r-j)), j)
                      for j in range(1, (r+1)//2+1))
        total = comb(n, h)
        require(lower*total < 10**6*good < (lower+1)*total, "sampling bound")
        print(size, "inputs, fixed", k+1, "draw", h, "from", n,
              "worst a", a, "fraction", good/total)
        if size == args.size:
            for path, masks in ((args.core, {2, *order[:k]}), (args.pool, order[k:])):
                if path:
                    path.write_text("".join(f"{x}\n" for x in sorted(masks)))


if __name__ == "__main__":
    main()
