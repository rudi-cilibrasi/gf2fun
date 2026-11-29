"""Certify all unordered products, ordered ratios, and uniform primitive translates of the q=1024 base.

Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_factor_base_pairs.py.
The factor-base inputs and their original-field power checks are in check_1229_complete_factor_base_logs.py.
"""

import argparse
import json
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import gcd, prod

from flint import fmpz_mod_poly_ctx

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_seven_integer_relations import get_field
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def cofactor_products(exponents):
    ring = fmpz_mod_poly_ctx(COFACTOR)
    values = [e % COFACTOR for e in exponents]
    level = [ring([-v, 1]) for v in values]
    while len(level) > 1:
        following = [level[j] * level[j + 1] for j in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            following.append(level[-1])
        level = following
    poly = level[0]
    if poly.degree() != len(values):
        raise ArithmeticError("incorrect exponent product polynomial")
    receipts = []
    for f, points in [(poly.derivative(), values), (poly, [-v for v in values])]:
        product_value = 1
        for value in f.multipoint_evaluate(points):
            product_value = product_value * int(value) % COFACTOR
        if gcd(product_value, COFACTOR) != 1:
            raise ArithmeticError("a cofactor prime divides a sum or a distinct difference")
        receipts.append(product_value)
    return receipts


def pair_indices(exponents):
    # Counts initially specify a subset of prime divisors of the index, allowing more.
    sums, differences = {}, {}
    masks = range(1 << len(PRIMES))
    for mask in masks:
        m = prod(p for j, p in enumerate(PRIMES) if mask >> j & 1)
        h = Counter(e % m for e in exponents)
        ordered = sum(c * h[-r % m] for r, c in h.items())
        sums[mask] = (ordered + h[0]) // 2
        differences[mask] = sum(c * (c - 1) for c in h.values())
    result = []
    for total in [sums, differences]:
        exact = total.copy()
        for j in range(len(PRIMES)):
            for mask in masks:
                if not mask >> j & 1:
                    exact[mask] -= exact[mask | (1 << j)]
        if any(x < 0 for x in exact.values()) or sum(exact.values()) != total[0]:
            raise ArithmeticError("incorrect inclusion-exclusion totals")
        result.append(
            {
                prod(p for j, p in enumerate(PRIMES) if mask >> j & 1): n
                for mask, n in exact.items()
                if n
            }
        )
    return result


def small_translate_distribution(exponents):
    """Count residue pairs at the first two primes by number of excluded masks."""
    first, second = PRIMES[:2]
    classes = [Counter(e % p for e in exponents) for p in (first, second)]
    sizes = []
    for prime, bins in zip((first, second), classes):
        counts = Counter(bins.values())
        counts[0] = prime - len(bins)
        sizes.append(counts)
    result = Counter()
    for a, count_a in sizes[0].items():
        for b, count_b in sizes[1].items():
            result[a + b] += count_a * count_b
    intersections = Counter((e % first, e % second) for e in exponents)
    for (r, s), overlap in intersections.items():
        separate = classes[0][r] + classes[1][s]
        result[separate] -= 1
        result[separate - overlap] += 1
    if sum(result.values()) != first * second or any(result[k] <= 0 for k in range(18)):
        raise ArithmeticError("incomplete small-prime translate distribution")
    return [result[k] for k in range(18)]


def check_pair_counting():
    # Force diagonal exceptions, repeated residues and intersections of all four tests.
    a, b, c, d = PRIMES
    values = [0, 1, -1, a, a, a * b, c * d, KNOWN, -KNOWN, KNOWN + 1]
    expect_sums = Counter(gcd(x + y, KNOWN) for j, x in enumerate(values) for y in values[j:])
    expect_diffs = Counter(
        gcd(x - y, KNOWN) for i, x in enumerate(values) for j, y in enumerate(values) if i != j
    )
    if pair_indices(values) != [expect_sums, expect_diffs]:
        raise ArithmeticError("small exhaustive comparison disagrees with inclusion-exclusion")


def last_prime_chunk(arguments):
    field_mask, targets, rows = arguments
    f = polynomial(field_mask)
    targets = [polynomial(x) for x in targets]
    p4 = PRIMES[3]
    base = polynomial(2).pow_mod(GROUP // p4, f)
    windows = []
    for _ in range((p4.bit_length() + 7) // 8):
        powers = [polynomial(1)]
        for _ in range(255):
            powers.append(powers[-1] * base % f)
        windows.append(powers)
        base = powers[-1] * base % f
    failures = [set() for _ in targets]
    for mask, exponent in rows:
        value = polynomial(1)
        for powers, digit in zip(windows, exponent.to_bytes(len(windows), "little"), strict=True):
            if digit:
                value = value * powers[digit] % f
        for target, bad in zip(targets, failures):
            if value == target:
                bad.add(mask)
    return failures


def sparse_translates(table, jobs):
    f, roots, logs, m = get_field()
    p4 = PRIMES[3]
    # Test equality with the inverse target projections without their p4 logarithms.
    targets = [mask_of(r.pow_mod(GROUP - GROUP // p4, f)) for r in roots[1:]]
    small = [{mask for mask, e in table.items() if gcd(e + log, m) != 1} for log in logs[1:]]
    rows = [(mask, e % p4) for mask, e in table.items()]
    chunk = (len(rows) + jobs - 1) // jobs
    arguments = [(mask_of(f), targets, rows[i : i + chunk]) for i in range(0, len(rows), chunk)]
    if jobs == 1:
        parts = [last_prime_chunk(arguments[0])]
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            parts = list(pool.map(last_prime_chunk, arguments))
    large = [set().union(*sets) for sets in zip(*parts, strict=True)]
    return [len(table) - len(a | b) for a, b in zip(small, large)], [len(a) for a in large]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, default=4, help="field workers for the six sparse translates"
    )
    args = parser.parse_args()
    if not 1 <= args.jobs <= 52488:
        parser.error("--jobs must be between 1 and the number of masks")
    receipt = json.loads((DATA / "degree-1229-factor-base-pairs.json").read_text())
    table = full_logarithms()
    n, exponents = len(table), list(table.values())
    if (
        n != 52488
        or GROUP != (1 << N) - 1
        or KNOWN != prod(PRIMES)
        or GROUP != KNOWN * COFACTOR
        or any(gcd(p, GROUP // p) != 1 for p in PRIMES)
    ):
        raise ArithmeticError("incorrect group order or factor-base size")
    unit_receipts = cofactor_products(exponents)
    if unit_receipts != receipt["cofactor_residues"]:
        raise ArithmeticError("incorrect cofactor product receipt")
    check_pair_counting()
    sums, differences = pair_indices(exponents)
    if (
        sums != {int(k): v for k, v in receipt["unordered_product_indices"].items()}
        or differences != {int(k): v for k, v in receipt["off_diagonal_ratio_indices"].items()}
        or sum(sums.values()) != n * (n + 1) // 2
        or sum(differences.values()) != n * (n - 1)
    ):
        raise ArithmeticError("incorrect primitive or exceptional pair counts")
    print(
        f"Unordered product indices: {sums}. Ordered off-diagonal ratio indices: {differences}. "
        f"The {n} diagonal ratios have index 2^{N}-1.",
        flush=True,
    )
    peaks, occupied = [], []
    for p in PRIMES:
        h = Counter(e % p for e in exponents)
        maximum = max(h.values())
        occupied.append(len(h))
        peaks.append((maximum, min(r for r, c in h.items() if c == maximum)))
    first, second = PRIMES[:2]
    if small_translate_distribution(exponents) != receipt["small_prime_translate_distribution"]:
        raise ArithmeticError("incorrect small-prime exclusion distribution")
    if (
        occupied != receipt["occupied_known_residues"]
        or [p[0] for p in peaks] != [9, 8, 1, 1]
        or [p[1] for p in peaks[:2]] != [18584, 18012]
        or any(e % first == peaks[0][1] and e % second == peaks[1][1] for e in exponents)
    ):
        raise ArithmeticError("incorrect class loads or overlapping maximum classes")
    two_prime = defaultdict(list)
    for mask, e in table.items():
        two_prime[e % (first * second)].append(mask)
    pairs = sorted(
        (a, b)
        for r, part in two_prime.items()
        for a in part
        for b in two_prime.get(-r % (first * second), ())
        if a <= b
    )
    if [list(pair) for pair in pairs] != receipt["two_prime_products"]:
        raise ArithmeticError("incorrect two-prime exceptional products")
    floor = int(json.loads((DATA / "degree-1229-prime-pair-front.json").read_text())["floor"])
    cap = 13
    if floor <= n or floor ** (cap + 1) <= COFACTOR:
        raise ArithmeticError("incorrect cofactor prime-count cap")
    lower = n - sum(p[0] for p in peaks) - cap
    known_fraction = prod(Fraction(p - d, p) for p, d in zip(PRIMES, occupied))
    all_primitive = known_fraction * (1 - Fraction(cap * n, floor))
    if lower != receipt["uniform_primitive_lower"] or all_primitive <= Fraction(785444, 10000000):
        raise ArithmeticError("incorrect uniform or simultaneous lower bound")
    early = [sorted(mask for mask, e in table.items() if gcd(e + t, GROUP) != 1) for t in range(4)]
    if early != receipt["first_four_shift_failures"]:
        raise ArithmeticError("incorrect first all-primitive shift")
    eligible, large_failures = sparse_translates(table, args.jobs)
    if eligible != receipt["sparse_known_eligible"] or any(large_failures):
        raise ArithmeticError("incorrect known-prime tests for the six sparse shifts")
    print(
        f"Minimum over nonzero shifts is {n - 19}-omega(C), at least {lower}. "
        f"All {n} are primitive for g^3. The fraction of simultaneous shifts exceeds 7.8544%."
    )
    print(
        f"Known-prime eligible counts for the six sparse roots: {eligible}. "
        f"Primitive lower bounds: {[x - cap for x in eligible]}."
    )


if __name__ == "__main__":
    main()
