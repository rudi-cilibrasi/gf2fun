"""Check 30 stage-two prefixes, residue restrictions and 3199 generators.

--replay recomputes the prefixes with GMP-ECM 7.0.5 (6.5 GiB per worker).
"""
import argparse
import gzip
import json
import os
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from math import comb, gcd, lcm, prod
from pathlib import Path

from check_1229_directed_moment import CERT as DIRECTED
from check_1229_floor_71 import DATA as EARLY
from check_1229_order_358 import CERT as ORDER
from check_1229_order_358111 import CERT as WEIGHTS, quotient
from check_1229_order_358182 import (
    ALL_END as U, BRIDGE, CERT as PRIOR, END as PREVIOUS, audit as prior_audit,
    generators, require, robust,
)
from check_1229_selective_floor import evaluation_sets, from_prefix
from check_1229_semismooth import (
    B1, COFACTOR, H, MAX_INDEX, STEP, Y, check_window_numbers, effective_interval,
    extract_products, later_base, maximal_power, prime_interval, product_digest,
)
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, modulus
from check_period_relations import checked_period_logs
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-order-358376.json.gz"
STARTS = [4998+377*i for i in range(4, 12)] + [9622+377*i for i in range(22)]
SHAPE = [2119382265, 16777216, 7879680, 88]
V = 1791614524602130446
FLOOR = 4403788501472036636269
LIMIT = 4390647896705826399005


def requested(i):
    left = STARTS[i] if i < len(STARTS) else 9622+377*(i-8)
    return left*10**14, (left+377)*10**14


def parse(output, base, i):
    row = from_prefix(output, base, *requested(i))
    numbers = extract_products(output)
    require(len(numbers) == 49, "wrong prefix length")
    return dict(parameters=row["parameters"], effective=row["effective"],
                products=list(map(str, numbers)), sha256=product_digest(numbers))


def replay(i, *, args, base, archive):
    lo, hi = requested(i)
    cmd = [args.ecm, "-v", "-v", "-pm1", "-x0", str(base), "-maxmem", "12500", "1", f"{lo}-{hi}"]
    lines = []
    count = 0
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, env={**os.environ, "OMP_NUM_THREADS": "1"}) as process:
        process.stdin.write(f"{COFACTOR}\n")
        process.stdin.close()
        try:
            for line in process.stdout:
                lines.append(line)
                if line.startswith("Product of R[i] = "):
                    count += 1
                    if count == 49:
                        break
        finally:
            if process.poll() is None:
                process.terminate()
    require(parse("".join(lines), base, i) == archive[i], f"prefix {i} disagrees")


def check_row(i, row, base):
    params = row["parameters"]
    require(params[:4] == SHAPE, "wrong native shape")
    bounds = effective_interval(*params)
    numbers = list(map(int, row["products"]))
    require(list(bounds) == row["effective"] and len(numbers) == 49
            and product_digest(numbers) == row["sha256"], "damaged prefix")
    check_window_numbers(base, *requested(i), *bounds, params[0], numbers)
    return bounds


def previous_rows(prior):
    def windows(path):
        with gzip.open(path) as f:
            return json.load(f)["windows"]

    old = (windows(EARLY)[4:12] + windows(DIRECTED) + windows(ORDER)
           + windows(WEIGHTS) + prior["windows"][5:])
    require(len(old) == 24, "incomplete prior archive")
    return old


def compare(row, earlier):
    require(earlier["parameters"] == row["parameters"] and len(earlier["selected"]) == 33
            and all(row["products"][j-1] == v for j, v in earlier["selected"]),
            "disagreement with previous selective products")


def audit(archive, prior, base):
    prior_audit(prior["windows"])
    old = previous_rows(prior)
    end = U
    for i, row in enumerate(archive):
        if i == 8:
            lo, hi = prior["windows"][4]["effective"]
            require(lo <= end+1 and end < hi == BRIDGE, "bridge gap")
            end = hi
        lo, hi = check_row(i, row, base)
        if i < len(old):
            compare(row, old[i])
        require(lo <= end+1 and end < hi, "gap between prefixes")
        end = hi
        if i == 23:
            require(end == PREVIOUS, "wrong continuation point")
    require(len(archive) == len(STARTS) and end == V, "incomplete coverage")
    print("1470 prefix products checked through", V)


def residues():
    wheel, _, size, count = SHAPE
    first, shifts = evaluation_sets(wheel, count)
    require(prod(map(len, first)) == size and wheel % 345 == 0, "wrong CRT parameters")
    a = {0}
    for group in first:
        a = {(i+j) % 345 for i in a for j in group}
    remaining = {2*(s-i) % 345 for s in shifts[49:] for i in a}
    units = {i for i in range(345) if gcd(i, 345) == 1 and i % 15 in (8, 11, 13, 14)}
    require(a == {165, 180} and len(remaining) == 78 and remaining == units - {
        59, 89, 119, 149, 179, 193, 209, 223, 239, 269}, "wrong residual classes")
    require((2**75-1)//STEP//(U+1) == 23 and (2**75-1)//STEP//(V+1) == 8, "wrong cap")
    for t in range(1, 24):
        allowed = {j for j in remaining if gcd(345, 1+STEP*t*j) == 1}
        classes = {(1+STEP*t*r) % 120 for r in range(1, 1380, 2)
                   if r % 345 in allowed and (1+STEP*t*r) % 8 in (1, 7)}
        require(bool(classes) == (t % 4 != 2 and t not in (1, 16)), "wrong multipliers")
        if t % 4 != 2:
            print(t, len(allowed), sorted(classes))
    require(all(gcd(15, 1+STEP*j) > 1 for j in remaining), "multiplier one survives")
    require(V < 3*U and FLOOR == 1+STEP*V < 2**75, "wrong floor")
    require((KNOWN*FLOOR)**1000 > 2**358376, "order bound")
    for b, k in ((73, 6), (74, 10), (75, 11), (76, 12), (80, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, "multiplicity bound")
    print("Every prime of C exceeds", FLOOR, "and survivor orders exceed 2^358.376")


def stripped():
    require(V < min((10**7+1)**3, (Y+1)**2, (10**7+1)*B1)
            and H > 17916 and MAX_INDEX > 3842*17916, "two large primes")
    cuts = [MAX_INDEX//(x+1) for x in (B1, 10**14, 10**15)]
    require(cuts == [2955727, 38424, 3842], "stage-one exponents")

    def power(p, n):
        return maximal_power(p, n) if p <= n else 1

    for bound, expected, bits, last in [(U, [6506, 1626, 157], 246, 31),
                                        (V, [17916, 4479, 434], 33, 15)]:
        residual = [bound//(x+1) for x in (10**14, 4*10**14, 4120699807673212)]
        require(residual == expected, "wrong stripping cuts")
        g = prod(min(power(p, a)//power(p, b) for a, b in zip(cuts, residual))
                 for p in prime_interval(2, cuts[-1]))
        require(g.bit_length() == bits and g % lcm(*range(1, last+1)) == 0, "wrong gcd")
        if bound == V:
            require(g == 7451163720 and (FLOOR+1)**2 > 1+STEP*V*g, "composite case")
        print("Stripping exponent", g)


def transfers():
    m = 319583
    cost = STEP*(m*m + 4*m**3 + m*m*(m-1)//2)
    require(cost == 361031878524145972088, "wrong transfer cost")
    n = 2**80
    j = FLOOR
    require(j**14 > COFACTOR > j**13, "wrong prime count")
    require(100*cost*(12*n*COFACTOR+n*j**13+13*j*COFACTOR) < 99*n*j*COFACTOR,
            "interval density")
    extended = cost + 9*comb(m, 4)
    require(extended == 4272662084031724780793 < j and 2**66*(j-extended)**13 > j**13, "CRT density")
    print("Transfer costs", cost, extended)


def single(prior):
    inputs, masks, rows, covered = generators()
    eligible = robust(inputs, rows, covered, prior["half"])
    counts = Counter(x.bit_length()-1 for x in covered)
    counts.subtract({13: 1, 26: 2, 52: 2})
    require(min(counts.values()) >= 0 and sum(counts.values()) == 10446, "wrong pessimistic list")
    with gzip.open(WEIGHTS) as f:
        weights = json.load(f)["weights"]
    low, high, score = quotient(counts, weights, floors=(LIMIT, LIMIT+1, FLOOR))
    require(low <= 1227 < high and LIMIT < FLOOR and 122700603 < score*100000 < 122700604,
            "directed index cutoff")
    require(min(eligible) == 8245 and 2 not in eligible, "wrong default omission")
    print("3199 generators after any one of 300 omissions. Score", float(score))
    return inputs, masks, rows, eligible


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--export", type=Path, help="write the 3199 retained masks")
    parser.add_argument("--omit", type=int, default=8245, help="mask to omit for export")
    parser.add_argument("--eligible", type=Path, help="write all 300 choices")
    args = parser.parse_args()
    with gzip.open(CERT) as f:
        archive = json.load(f)["windows"]
    with gzip.open(PRIOR) as f:
        prior = json.load(f)
    base = later_base(10**15)
    audit(archive, prior, base)
    residues()
    stripped()
    transfers()
    if args.replay:
        work = partial(replay, args=args, archive=archive, base=base)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(work, range(len(archive))))
    inputs, masks, rows, eligible = single(prior)
    if args.eligible:
        args.eligible.write_text("".join(f"{p}\n" for p in sorted(eligible)))
    if args.export:
        require(args.omit in eligible, "ineligible omission")
        args.export.write_text("".join(f"{p}\n" for p in sorted(inputs - {args.omit})))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                "invalid interior taps")
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), "reducible candidate")
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        missing = inputs - logs.keys()
        require(missing <= eligible and len(missing) <= 1, "incomplete logarithms")
        print(given, "supplied,", len(logs), "verified for", args.taps)
        print("Full order proved")


if __name__ == "__main__":
    main()
