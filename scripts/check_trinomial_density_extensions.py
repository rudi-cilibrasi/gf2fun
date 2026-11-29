"""Bound the density of degrees requiring five terms by sieving fields through degree 34.

By default, replay the density arithmetic from the archived local counts.
To recompute all counts from scratch, build the integer-only backend with
g++ -O3 -std=c++17 scripts/sieve_trinomial_residues.cpp -o /tmp/trinomial-sieve
and pass that executable as the argument. The largest field needs about 8 GiB.
"""

import argparse
import gzip
import json
import subprocess
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from check_trinomial_density import (
    dilation_bound, field_periods, field_polynomials, prime_factors, sum_over_residues, surviving_residues, totient,
)

THROUGH = 34
PRIME_LIMIT = 400
ARCHIVE = Path(__file__).resolve().parents[1] / "data" / "trinomial-residue-counts-34.json.gz"


def small_odd_orders(limit):
    orders = {}
    for p in range(3, limit+1, 2):
        if list(prime_factors(p)) != [p]:
            continue
        h = p-1
        for ell in prime_factors(p-1):
            while h % ell == 0 and pow(2, h//ell, p) == 1:
                h //= ell
        if h % 2:
            orders[p] = h
    return orders


def read_counts(lines, period, common):
    all_counts, units = [], []
    for i, line in enumerate(lines):
        residue, count, unit_count = map(int, line.split())
        if residue != i or not 0 <= unit_count <= count <= period//common:
            raise ValueError("invalid residue counts")
        all_counts.append(count)
        units.append(unit_count)
    if len(units) != common:
        raise ValueError("incomplete residue table")
    return all_counts, units


def residue_tables(backend, through, orders):
    degrees, periods, base = field_periods(through)
    moduli = field_polynomials()
    multiplier = lcm(*orders.values())
    archive = json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    if archive["through"] != through or archive["odd_order_prime_limit"] != PRIME_LIMIT:
        raise ArithmeticError("unexpected residue archive parameters")
    if [field["degree"] for field in archive["fields"]] != list(degrees):
        raise ArithmeticError("incomplete field list")
    tables = []
    for d, period, field in zip(degrees, periods, archive["fields"], strict=True):
        common = gcd(base, period)
        refined = gcd(common*multiplier, period)
        counts = field["surviving"], field["units"]
        if (field["stride"] != refined or any(len(col) != refined for col in counts)
                or any(not 0 <= u <= a <= period//refined for a, u in zip(*counts))):
            raise ArithmeticError(f"invalid counts for degree {d}")
        if backend:
            proc = subprocess.run([backend, str(d), str(moduli[d]), str(refined)],
                                  capture_output=True, text=True, check=True)
            if read_counts(proc.stdout.splitlines(), period, refined) != counts:
                raise ArithmeticError(f"native sieve differs from archive in degree {d}")
            print(f"Verified field of degree {d}, with {refined:,} local rows.", flush=True)
        tables.append((period, common, refined, *counts))
    return base, tables


def class_fraction(base, tables, h=1, *, units=False):
    compressed = []
    for period, common, refined, all_counts, unit_counts in tables:
        if units and h != 1:
            raise ValueError("prime classes use the original degree")
        counts = unit_counts if units else all_counts
        stride = gcd(common*h, period)
        if refined % stride:
            raise ValueError("refinement does not determine the required counts")
        # Given v = a mod common, hv runs through the class ha mod stride.
        # Each element of that class occurs stride/common times.
        totals = [sum(counts[b::stride]) for b in range(stride)]
        compressed.append((common, [totals[h*a % stride]*(stride//common) for a in range(common)]))
    period = lcm(*(m for m, *_ in tables))
    return Fraction(sum_over_residues(compressed, base), totient(period) if units else period)


def check(base, tables, orders):
    primitive = Fraction(1, 8) + (1-class_fraction(base, tables))/4
    prime_degrees = (1-class_fraction(base, tables, units=True))/2
    old_loss = dilation_bound()[0]
    outside = old_loss - sum(Fraction(1, 4*p*h) for p, h in orders.items())
    pair_loss = sum(Fraction(1, 4*p*q*lcm(h, j))
                    for (p, h), (q, j) in combinations(orders.items(), 2))
    pure_loss = sum(class_fraction(base, tables, h)/(4*h*(p-1)) for p, h in orders.items())
    irreducible = primitive - outside - pair_loss - pure_loss
    for label, density in (("No primitive trinomial", primitive), ("No irreducible trinomial", irreducible),
                           ("No irreducible trinomial among primes", prime_degrees)):
        print(f"{label}: {density} (lower density {float(density):.9%}).")
    print(f"Dilation loss bound {float(outside+pure_loss+pair_loss):.9%} (rounded).")
    return primitive, irreducible, prime_degrees


def tower_density(through=25, exponent_period=12):
    """Cover each odd exponent class using any of the available fields."""
    degrees, periods, base = field_periods(through)
    moduli = field_polynomials()
    tables = []
    for d, m in zip(degrees, periods):
        common = gcd(base, m)
        root_free = surviving_residues(d, moduli[d])
        seen = bytearray(m)
        local = [Counter() for _ in range(common)]
        for u in range(1, m):
            if seen[u] or gcd(u, m) != 1:
                continue
            powers = [1]
            x = u
            while x != 1:
                powers.append(x)
                x = x*u % m
            order = len(powers)
            g = gcd(exponent_period, order)
            uncovered = {j % g for j, x in enumerate(powers) if root_free[x]}
            # The generators u^t of this cyclic subgroup differ by a
            # permutation of the exponent classes modulo g.
            masks = {t: sum(1 << j for j, a in enumerate(range(1, exponent_period, 2))
                            if a*t % g not in uncovered)
                     for t in range(g) if gcd(t, g) == 1}
            for t, x in enumerate(powers):
                if gcd(t, order) == 1:
                    seen[x] = 1
                    local[x % common][masks[t % g]] += 1
        if sum(sum(hist.values()) for hist in local) != totient(m):
            raise ArithmeticError("incomplete partition of the local units")
        tables.append((common, local))

    # Inclusion-exclusion over classes missed by every field. The CRT
    # counting here conditions on the same residue for all shared periods.
    count = 0
    for subset in range(1 << (exponent_period//2)):
        avoiding = [(common, [sum(c for mask, c in hist.items() if not mask & subset)
                              for hist in local]) for common, local in tables]
        count += (-1)**subset.bit_count() * sum_over_residues(avoiding, base)
    return Fraction(count, 2*totient(lcm(*periods)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, nargs="?")
    parser.add_argument("--prime-towers", action="store_true", help="cover all odd powers of each prime")
    args = parser.parse_args()
    if args.prime_towers:
        density = tower_density()
        if density != Fraction(119047090047511622883436135601, 390152729537386905600000000000):
            raise ArithmeticError("the all-odd-power density differs from the certificate")
        print(f"All odd powers exclude irreducible trinomials for a prime fraction at least {density}.")
        return
    orders = small_odd_orders(PRIME_LIMIT)
    backend = args.backend.resolve() if args.backend else None
    base, tables = residue_tables(backend, THROUGH, orders)
    bounds = check(base, tables, orders)
    thresholds = (362101, 360048, 483303)
    if any(result <= Fraction(minimum, 10**6) for result, minimum in zip(bounds, thresholds, strict=True)):
        raise ArithmeticError("the exact fractions do not imply the stated density bounds")


if __name__ == "__main__":
    main()
