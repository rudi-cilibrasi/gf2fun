"""Verify signed degree-forty substitutions in the actual Product denominator.

Requires python-flint and SymPy. --sector and --dyadic together also reconstruct
the signed input coefficients from the original degree-80 pencils (NumPy and
about 10 GB of temporary disk). Their builds are described in
check_1229_product_quadratic_sector.py. An already collected signed ledger
can instead be checked with --signed-directory.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import gcd, isqrt
from pathlib import Path

from flint import fmpz_mod_poly_ctx

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_factor_base_orders import read_table
from check_1229_isogeny_logs import Q, pullback
from check_1229_octic_joint_terminal_descent import ARCHIVE as OCTICS
from check_1229_norm_height import sparse_root
from check_1229_product_quadratic_sector import ARCHIVE as SECTOR, sector
from check_1229_three_place_quotients import require
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-product-isogeny-compression.json.gz"


def factor_fibres(batch):
    result = []
    for m in batch:
        factors = polynomial(pullback(m)).factor()[1]
        require(len(factors) == 5 and all(f.degree() == 40 and e == 1 for f, e in factors),
                "pullback is not five distinct degree-forty primes")
        parent = polynomial(m)
        require(parent.factor()[1] == [(parent, 1)], "parent is reducible")
        result.append(sorted(mask_of(f) for f, _ in factors))
    return result


def signed_control(directory, raw):
    import numpy as np
    bins = defaultdict(list)
    for m in raw:
        bins[(m >> 31) & 255].append(m)
    for bucket, requested in bins.items():
        ledger = np.memmap(directory/f"{bucket}.bin", dtype=[("m", "<u8"), ("w", "<i8")], mode="r")
        wanted = np.array(sorted(requested), dtype=np.uint64)
        pos = np.minimum(np.searchsorted(ledger["m"], wanted), len(ledger)-1)
        actual = np.where(ledger["m"][pos] == wanted, ledger["w"][pos], 0)
        require(all(raw[int(m)] == w for m, w in zip(wanted, actual, strict=True)),
                f"collected coefficient differs in bucket {bucket}")


def cofactor_intervals(offsets, length, stride):
    """Verify that different selected offsets stay different at every p dividing C."""
    ctx = fmpz_mod_poly_ctx(COFACTOR)
    variable = ctx.gen()

    def interval_polynomial(lo, hi):
        if hi-lo <= 32:
            product = ctx.one()
            for j in range(lo, hi):
                product *= variable+j
            return product
        mid = (lo+hi)//2
        return interval_polynomial(lo, mid)*interval_polynomial(mid, hi)

    inverse = pow(stride, -1, COFACTOR)
    points = [(a-b)*inverse % COFACTOR for i, a in enumerate(offsets) for b in offsets[:i]]
    probe = interval_polynomial(1-length, length)
    cross = 1
    for value in probe.multipoint_evaluate(points):
        cross = cross*int(value) % COFACTOR
    same = 1
    for j in range(1, length):
        same = same*j % COFACTOR
    require(gcd(cross*same, COFACTOR) == 1, "two offsets coincide at a cofactor prime")
    return cross


def whole_products(field, h, pure_steps, offsets):
    """Count the full-root signed products and their four primary exceptions."""
    require(pure_steps == Counter({-1: 82_274, -2: 3, Q: 21}) and len(offsets) == 193,
            "incorrect split between constant and calibrated increments")
    # Every interval from the -1 rows overlaps the next one for the -2 and q rows.
    lo, hi = -Q*pure_steps[Q], pure_steps[-1]+2*pure_steps[-2]
    length = hi-lo+1
    stride = 40*h % GROUP
    require(gcd(stride, GROUP) == 1, "the progression step is not primitive")
    prime = PRIMES[2]
    positions = sorted(o*pow(stride, -1, prime) % prime for o in offsets)
    gaps = [b-a for a, b in zip(positions, positions[1:]+[positions[0]+prime], strict=True)]
    require(min(gaps) == 202_733_774_915_814_761 and min(gaps) >= length,
            "incorrect minimum circular separation of interval starts")
    root = sparse_root("product", field).pow_mod(1 << 110, field)
    base = polynomial(2)
    width = isqrt(length)+1
    bad = [set() for _ in offsets]
    primary = []
    for prime in PRIMES:
        projection = GROUP//prime
        g = base.pow_mod(projection, field)
        jump = g.pow_mod(stride % prime, field)
        inverse_jump = jump.pow_mod((-width) % prime, field)
        target = root.pow_mod(GROUP-projection, field)
        # Eight low coefficients filter the equality checks. Each survivor is
        # compared as a full field polynomial, so matching keys need not be unique.
        def key(value):
            return tuple(int(value[i]) for i in range(8))

        lookup = defaultdict(list)
        point = polynomial(1)
        for j in range(width):
            lookup[key(point)].append((point, j))
            point = point*jump % field
        count = 0
        for i, offset in enumerate(offsets):
            point = target*g.pow_mod((-offset-stride*lo) % prime, field) % field
            for start in range(0, length, width):
                for candidate, j in lookup.get(key(point), ()):
                    if candidate == point and start+j < length:
                        bad[i].add(lo+start+j)
                        count += 1
                point = point*inverse_jump % field
        primary.append(count)
    total = length*len(offsets)
    fails = sum(map(len, bad))
    require(0 not in bad[0], "the sparse root fails a primary check")
    cross = cofactor_intervals(offsets, length, stride)
    lower = total-fails-13
    print(f"{total:,} distinct full-root products, primary exceptions {primary}, "
          f"union {fails}. At least {lower:,} are primitive.")
    return total, primary, fails, lower, cross


def check(args):
    with gzip.open(ARCHIVE, "rt") as stream:
        data = json.load(stream)
    with gzip.open(SECTOR, "rt") as stream:
        old = json.load(stream)
    octics = json.loads(OCTICS.read_text())["summary"]
    field_mask, _ = read_table()
    field = polynomial(field_mask)
    x = polynomial(2)
    base = full_logarithms()
    h = (1+2*base[3]) % GROUP
    require(x.pow_mod(h, field) == polynomial(10) and
            polynomial(10).pow_mod(Q, field)*x % field == polynomial(37).pow_mod(Q, field),
            "incorrect field model or denominator logarithm")
    inverse = pow(Q, -1, GROUP)
    previous = {m: (w, 0) for m, w, _ in old["terms"]}
    for _, _, _, terms, _, numerator, denominator, _ in old["rows"]:
        for m, multiplicity, w in terms:
            if m in previous:
                require(previous[m][0] == w, "inconsistent earlier incidence")
            else:
                previous[m] = (w, (w-numerator*pow(denominator, -1, GROUP)*multiplicity) % GROUP)
    previous[0x10148edd571] = (0, 5*int(octics["signed_product"]["0x10148edd571"], 16) % GROUP)
    initial = (int(old["exponent"])-5*int(octics["product_offset"], 16)) % GROUP
    logs = {int(m, 16): int(e, 16) for m, e in data["logs"].items()}
    for m, e in logs.items():
        require(0 <= e < GROUP and x.pow_mod(e, field) == polynomial(m),
                f"numerical logarithm fails for {m:#x}")

    rows = data["rows"]
    parents = [r[0] for r in rows]
    require(parents == sorted(set(parents)), "duplicated or unordered parent")
    batches = [parents[i:i+512] for i in range(0, len(rows), 512)]
    used = set()
    observed = {}
    known_used = set()
    accumulated = defaultdict(lambda: polynomial(1))
    gain = exponent = 0
    known_products = Counter()
    pure_steps = Counter()
    offsets = [0]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        children = (row for part in pool.map(factor_fibres, batches) for row in part)
        for (parent, t, *raw), child in zip(rows, children, strict=True):
            labels = [parent, *child]
            require(len(set(labels)) == 6 and len(raw) == 6 and parent.bit_length() == 41 and t,
                    "invalid six-place substitution")
            step = [-t*inverse, t, t, t, t, t]
            reduction = 0
            rhs = 40*h
            for i, (m, old_w, change) in enumerate(zip(labels, raw, step, strict=True)):
                require(m not in observed or observed[m] == old_w, "inconsistent raw coefficients")
                observed[m] = old_w
                prior, w = previous.get(m, (old_w, old_w))
                require(prior == old_w, "conflicting previous signed incidence")
                if m in logs:
                    require(w % GROUP == 0, "known active place was not already absorbed")
                    known_used.add(m)
                    rhs += inverse*logs[m] if i == 0 else -logs[m]
                else:
                    require(m not in used, "two rows share an unlogged place")
                    used.add(m)
                    reduction += int(bool(w % GROUP))-int(bool((w-change) % GROUP))
                    accumulated[change] = accumulated[change]*polynomial(m) % field
            require(reduction > 0, "substitution did not reduce signed support")
            gain += reduction
            exponent = (exponent+t*rhs) % GROUP
            if any(m in logs for m in labels):
                offsets.append((offsets[-1]-t*rhs) % GROUP)
            else:
                pure_steps[t] += 1
            if parent in logs:
                product_log = (40*h+inverse*logs[parent]) % GROUP
                require(x.pow_mod(product_log, field) == polynomial(pullback(parent)) % field,
                        "full five-factor product logarithm failed")
                known_products[gcd(product_log, GROUP)] += 1
    require(known_used == logs.keys() and gain == data["gain"] and
            known_products == Counter({int(k): v for k, v in data["known_parent_indices"].items()})
            and sum(known_products.values()) == data["known_parent_products"],
            "numerical coverage or support gain differs")
    actual_ratio = polynomial(1)
    for e, product in accumulated.items():
        actual_ratio = actual_ratio*product.pow_mod(e % GROUP, field) % field
    combined = (initial+exponent) % GROUP
    require(actual_ratio == x.pow_mod(exponent, field) and exponent == int(data["offset"], 16)
            and combined == int(data["exponent"], 16) and data["initial_support"] == 1_068_169_225,
            "incorrect original-field aggregate, final exponent or baseline")
    total, primary, failures, lower, cross = whole_products(field, h, pure_steps, offsets)
    require([total, primary, failures, lower] == data["whole_root_family"]
            and cross == int(data["cofactor_cross"], 16),
            "incorrect complete-root progression count")
    if args.signed_directory:
        signed_control(args.signed_directory, observed)
    if args.sector:
        sector(old, field_mask, args.dyadic.resolve(), args.sector.resolve(), args.jobs,
               observed, args.temp_directory)
    print(f"{len(rows):,} disjoint substitutions remove {gain:,} degree-forty places. "
          f"{data['initial_support']-gain:,} degree-forty and four degree-sixteen places remain.")
    print(f"{len(logs)} individual and {sum(known_products.values())} five-prime numerical "
          f"logarithms verified. Five-prime order indices {dict(known_products)}. "
          f"Incremental and final multiplier indices {gcd(exponent,GROUP)}, {gcd(combined,GROUP)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--signed-directory", type=Path)
    parser.add_argument("--sector", type=Path)
    parser.add_argument("--dyadic", type=Path)
    parser.add_argument("--temp-directory", type=Path)
    args = parser.parse_args()
    if args.jobs < 1 or bool(args.sector) != bool(args.dyadic):
        parser.error("supply a positive job count and both optional sector executables")
    check(args)


if __name__ == "__main__":
    main()
