"""Exact directed character estimate with signed sets of up to three factors."""
import argparse
import gzip
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from operator import mul
from pathlib import Path

from flint import fmpz_poly

from check_1229_order_358182 import (CERT as PRIOR, FLOOR, audit, generators, require, robust)
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, irreducible_counts, modulus
from check_period_relations import checked_period_logs, closure
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-triple-moment.json.gz"


def multiplicities(m, limit):
    """Labels are grouped by type and total degree."""
    n = {(0, 0): 1}
    for s in (1, -1):
        for d in m:
            n[s, d] = m[d]
    pairs = {j: sum(m[e]*(m[j-e]-(2*e == j)) for e in range(15, j-14))
             for j in range(30, limit+1)}
    for s in (2, -2, 0):
        for j, v in pairs.items():
            require(v % 2 == 0, "odd ordered pair count")
            n[s, j] = v if not s else v//2
    # Distinguished degree d followed by an ordered pair of total degree j.
    triples = {}
    for d in m:
        for j in range(30, limit-d+1):
            triples[d, j] = sum(m[d]*(m[e]-(e == d))*(m[j-e]-(j-e == d)-(j-e == e))
                                for e in range(15, j-14))
            require(triples[d, j] % 2 == 0, "odd pair count after exclusion")
    for s in (3, -3, 4, -4):
        for k in range(45, limit+1):
            v = sum(triples[d, k-d] for d in range(15, k-29))
            require(v % 6 == 0, "invalid ordered triple count")
            n[s, k] = v//6 if abs(s) == 3 else v//2
    return n, triples


def moment(counts, compact, length, limit):
    available = irreducible_counts(limit)
    m = {d: available[d]-counts[d] for d in range(15, limit+1)}
    require(min(m.values()) >= 0 and max(counts) <= limit, "invalid counts")
    sizes, triples = multiplicities(m, limit)
    require(length % 2 == 1, "odd length parameter required")
    scale = length//2
    kernel = [0]+[1+sum(d*n for d, n in counts.items() if k % d == 0)
                  for k in range(1, length+1)]

    def vector(a, shift):
        # Double even entries of the left operand at even displacements.
        support = [i for i, v in enumerate(a) if v] or [0]
        left = [v if i % 2 else 2*v for i, v in enumerate(a)]
        return a, left, shift, support[0], support[-1]+1

    def self_terms(v, coeff):
        # Two polynomial products give all even and odd auto-correlations.
        a, left, shift, lo, hi = v
        rev = fmpz_poly(a[lo:hi][::-1])
        corr = [(fmpz_poly(b[lo:hi])*rev).coeffs() for b in (left, a)]
        cost = 0
        for k in range(1, hi-lo):
            cost += (coeff[k]*int(corr[k % 2][hi-lo-1-k])) << (scale-k//2)
        return (2*cost) << (2*shift)

    y = {}
    for key, (shift, values) in zip(sizes, compact, strict=True):
        require(type(shift) is int and 0 <= shift <= 256 and len(values) == length+1
                and all(type(v) is int and 0 <= v < 2**23 for v in values), "bad vector")
        y[key] = vector(values, shift)

    norm = loops = edges = 0
    total = [0]*(length+1)
    for key, n in sizes.items():
        a, left, shift, _, _ = y[key]
        norm += n*sum(map(mul, a, left)) << (scale+2*shift)
        for i, v in enumerate(a):
            total[i] += (n*v) << shift
        if any(a):
            loops += n*self_terms(y[key], kernel)
    require(norm > 0, "zero norm")
    for d in m:
        def link(a, b):
            x, even, s, l, r = y[a]
            z, _, t, u, v = y[b]
            lo, hi = max(l, u-d), min(r, v-d)
            if lo >= hi:
                return 0
            return sum(map(mul, (x if d % 2 else even)[lo:hi], z[lo+d:hi+d])) << (scale-d//2+s+t)
        edges += 2*d*m[d]*(link((0, 0), (1, d)) + link((-1, d), (0, 0)))
        for e in range(15, limit-d+1):
            k = d+e
            edges += 2*d*m[d]*(m[e]-(d == e))*(
                link((1, e), (2, k)) + link((-2, k), (-1, e)) +
                link((-1, e), (0, k)) + link((0, k), (1, e)))
        for j in range(30, limit-d+1):
            k = d+j
            edges += d*triples[d, j]*(
                link((2, j), (3, k)) + link((-3, k), (-2, j)) +
                link((-2, j), (-4, k)) + link((4, k), (2, j)) +
                2*link((0, j), (4, k)) + 2*link((-4, k), (0, j)))
    penalty = self_terms(vector(total, 0), [1+2**k for k in range(length+1)])
    return loops+edges, penalty, norm


# Input size, length parameter, degree limit, closure, Omega bound, order exponent.
CASES = ((2880, 301, 140, 9440, 1, 1085),
         (2725, 421, 190, 8710, 2, 1027),
         (2700, 439, 194, 8616, 2, 1017),
         (2530, 585, 274, 8205, 3, 944),
         (2350, 723, 330, 7448, 4, 875))


def expand(data, length):
    for shift, lo, hi, knots in data:
        require(all(type(x) is int for x in (shift, lo, hi, *knots))
                and 0 <= lo <= hi <= length and len(knots) == 1+(hi-lo+3)//4
                and all(0 <= x < 65536 for x in knots), "bad sample")
        a = [0]*(length+1)
        for j in range(lo, hi+1):
            b, r = divmod(j-lo, 4)
            v = knots[b]
            if r:
                t = min(4, hi-j+r)
                v += r*(knots[b+1]-v)//t
            a[j] = v*(99 if j % 2 else 70)
        yield shift, a


def check(job):
    case, counts, weights = job
    size, length, limit, _, omega, bits = case
    a, b, z = moment(counts, expand(weights, length), length, limit)
    require(a > 1227*z, "insufficient moment")
    bound = b//(a-1227*z)
    print(size, "index at most", bound, flush=True)
    require(1 <= bound < FLOOR**(omega+1) and bound << bits < 2**DEGREE-1,
            "insufficient index bound")


def prepare(inputs, rows, eligible):
    with gzip.open(CERT) as f:
        records = json.load(f)
    batches, jobs = {}, []
    previous = inputs-eligible
    for case, record in zip(CASES, records, strict=True):
        size, _, _, number, _, _ = case
        omit = record["omit"]
        current = inputs-eligible-set(omit)
        require(len(current) == size and current < previous and 2 in current
                and len(omit) == 2900-size, "incorrect input set")
        batches[size] = previous = current
        covered = closure(rows, current)
        require(len(covered) == number, "incorrect closure")
        jobs.append((case, Counter(x.bit_length()-1 for x in covered), record["weights"]))
    return batches, jobs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--export", type=Path, help="write masks one per line")
    parser.add_argument("--size", type=int, choices=[c[0] for c in CASES], default=2880)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    args = parser.parse_args()
    with gzip.open(PRIOR) as f:
        record = json.load(f)
    audit(record["windows"])
    inputs, masks, rows, covered = generators()
    eligible = robust(inputs, rows, covered, record["half"])
    batches, jobs = prepare(inputs, rows, eligible)
    with ProcessPoolExecutor(args.workers) as pool:
        list(pool.map(check, jobs))
    if args.export:
        args.export.write_text("".join(f"{p}\n" for p in sorted(batches[args.size])))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                "invalid interior taps")
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), "reducible candidate")
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(batches[args.size] <= logs.keys(), "incomplete logarithms")
        print(given, "supplied,", len(logs), "verified for", args.taps)
        for size, _, _, _, omega, bits in CASES:
            if batches[size] <= logs.keys():
                print(f"{size} masks prove order > 2^{bits}, index Omega <= {omega}")
                break


if __name__ == "__main__":
    main()
