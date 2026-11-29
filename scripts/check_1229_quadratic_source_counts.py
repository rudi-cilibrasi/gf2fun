"""Audit all smooth rank-two pencils for the 343 cubics in the direct quintic equation."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
import gzip
import json

from check_1229_hermitian_descent import element, matrix, numerator, pencil, relative_factor
from check_1229_quintic_quadratic_frontier import SHORTEST
from check_1229_seroussi_quintic_pencil import ARCHIVE, reconstruct, require
from find_1229_hermitian_descent import Constants, divisibility_space, rank_two_plane


@cache
def field_tables():
    return Constants()


def quadratic_count(h):
    count = 0
    for f in pencil(h):
        if f.degree() == 2 and not f[1].is_zero():
            count += int((f[0] * f[2] / f[1]**2).trace())
    return count


def audit(job):
    mask, selected, expected = job
    t = relative_factor(mask)
    basis = divisibility_space(t)
    require(len(basis) == 3, "divisibility conditions do not give a projective plane")
    values = []
    for entries in rank_two_plane(basis, field_tables()):
        h = matrix([element(v) for v in entries])
        if not any(h[i][i] * h[j][j] != h[i][j] * h[j][i]
                   for i in range(3) for j in range(i)):
            continue
        residual, rem = divmod(numerator(h), t)
        require(rem.is_zero(), "pencil misses its prescribed cubic")
        if residual.is_zero() or any(f.degree() > 2 for f, _ in residual.factor()[1]):
            continue
        count = quadratic_count(h)
        values.append((count, entries))
    require(sorted(n for n, _ in values) == expected and min(values)[1] == selected,
            f"source count or minimizing matrix differs for {mask:#x}")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--mask", type=lambda x: int(x, 0), help="restrict the audit to one incoming cubic")
    args = parser.parse_args()
    require(args.jobs >= 1, "worker count must be positive")
    parent = json.loads(ARCHIVE.read_text())
    terms, summary = reconstruct(parent, cubic_sources=True)
    require(json.loads(json.dumps(summary)) == parent["cubic_source_receipt"], "wrong quintic source")
    masks = sorted(p for p in terms if p.bit_length() == 61)
    with gzip.open(SHORTEST, "rt") as stream:
        archive = json.load(stream)
    jobs = list(zip(masks, archive["hermitian"], archive["quadratic_counts"], strict=True))
    require(len(jobs) == 343, "incorrect cubic support")
    if args.mask is not None:
        jobs = [job for job in jobs if job[0] == args.mask]
        require(jobs, "mask absent from the specified quintic")
    distribution = Counter()
    minimum_sum = 0
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for counts in pool.map(audit, jobs):
            distribution.update(counts)
            minimum_sum += min(counts)
    print(f"Verified {sum(distribution.values()):,} eligible pencils for {len(jobs)} cubics.")
    print(f"Quadratic source counts range from {min(distribution)} to {max(distribution)}.")
    print(f"The sum of the separate minima is {minimum_sum:,}.")


if __name__ == "__main__":
    main()
