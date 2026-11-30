"""Verify the minimum-weight norm pullbacks in relative degrees 2, 3, 4, 5.

Build check_1229_sparse_norm_lifts.cpp with C++17, NTL and GMP and provide
the executable path. --census replays the four exhaustive weight minima
and the arbitrary-outer-polynomial cubic test.
"""

import argparse
from functools import cache
import gzip
import json
from math import comb, gcd, prod
from pathlib import Path
from random import Random
import subprocess

from flint import fmpz
import numpy as np

from check_1229_elliptic_monomial_graphs import exponents
from check_1229_frobenius_height import read_supports
from check_1229_quadratic_elliptic_cardinalities import check_ecpp
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_scalar_order_bound import gcd_poly
from check_three_point_sparse_pullbacks import require


# Each listed polynomial and its reciprocal are counted. Masks encode binary
# coefficients from constant term upward. A single outer orientation suffices.
RECORDS = {
    2: (97, ((4, 3, (1, 2, 627)), (4, 3, (1, 3, 1184)))),
    3: (69, ((10, 1, (1, 512, 1227)),)),
    4: (57, ((16, 3, (1, 969, 1219)),)),
    5: (75, ((36, 1, (1, 6, 1088)), (40, 1, (1, 6, 1088)))),
}


def pencils(d):
    for b in range(1, 1 << d):
        for a in range(1 << d, 2 << d):
            if a < (a ^ b) and gcd_poly(a, b) == 1:
                yield a, b


def multiply_by_power(value, positions, exponent):
    for k in exponents(exponent):
        result = 0
        for j in positions:
            result ^= value << (j << k)
        value = result
    return value


def basis(a, b):
    a_positions, b_positions = tuple(exponents(a)), tuple(exponents(b))
    return [multiply_by_power(multiply_by_power(1, a_positions, i), b_positions, N-i)
            for i in range(N+1)]


def from_taps(rows, taps):
    value = rows[0] ^ rows[-1]
    for k in taps:
        value ^= rows[k]
    return value


def mask_line(f):
    return " ".join(map(str, (f.bit_count(), *exponents(f))))


def native(backend, mode, lines):
    output = subprocess.run([str(backend), mode], input="\n".join(lines)+"\n", text=True,
                            check=True, capture_output=True).stdout.splitlines()
    require(all(v in ("0", "1") for v in output), "invalid NTL response")
    return [v == "1" for v in output]


def weight_census(backend):
    inputs = read_supports()
    for d, (weight, expected) in RECORDS.items():
        candidates = []
        count = 0
        for a, b in pencils(d):
            if b % 2 == 0:
                continue
            if a & 1:
                a ^= b
            if (a == 1 << d and b == 1) or all(i % 2 == 0 for i in exponents(a | b)):
                continue
            count += 1
            rows = basis(a, b)
            base = rows[0] ^ rows[-1]
            for i, j, k in inputs:
                if d == 2 and (k != N-1 if b == 1 else i != 1):
                    # Artin-Schreier trace of r or its inverse must be one.
                    continue
                f = base ^ rows[i] ^ rows[j] ^ rows[k]
                if f.bit_count() <= weight:
                    candidates.append((a, b, (i, j, k), f))
        require(count == {2: 2, 3: 10, 4: 40, 5: 170}[d], "missing normalized maps")
        passed = native(backend, "irreducible", [mask_line(row[3]) for row in candidates])
        require(len(passed) == len(candidates), "missing irreducibility results")
        winners = []
        for (a, b, taps, f), ok in zip(candidates, passed):
            if ok:
                require(f.bit_count() == weight, "smaller irreducible pullback")
                winners.append((a, b, taps))
        require(set(winners) == set(expected), "incorrect set of minimizers")
        print("Relative degree", d, "minimum", weight, "oriented lifts", 2*len(winners), flush=True)


def parity_tests(rows, width):
    # Generate dual vectors. The leading degrees of the rows increase strictly,
    # so correcting one parity preserves every previous parity.
    rng = Random(8873)
    checks = []
    for _ in range(54):
        vector = rng.getrandbits(width+1)
        for row in rows:
            if (row & vector).bit_count() % 2:
                vector ^= 1 << (row.bit_length()-1)
        require(all((row & vector).bit_count() % 2 == 0 for row in rows), "invalid dual vector")
        checks.append(vector)
    return np.array([sum(((v >> j) & 1) << i for i, v in enumerate(checks))
                     for j in range(width+1)], dtype=np.uint64)


def cubic_gaps():
    n = 3*N
    count = 0
    for a, b in pencils(3):
        if (a, b) == (8, 1):
            continue
        count += 1
        signatures = parity_tests(basis(a, b), n)
        target = signatures[0] ^ signatures[-1]
        taps = signatures[1:-1]
        require(not np.any(taps == target), "possible trinomial")
        sorted_taps = np.sort(taps)
        # Including repeated positions can only enlarge this trial set.
        for j in range(1, len(taps)):
            wanted = target ^ taps[j] ^ taps[:j]
            loc = np.searchsorted(sorted_taps, wanted)
            require(not np.any(sorted_taps[np.minimum(loc, len(taps)-1)] == wanted),
                    "possible five-term pullback")
    require(count == 15, "missing binary cubic pencil")
    require((49-1)*(49+2)//2 < N and comb(19, 3)+comb(18, 2) < N, "height threshold failed")
    print("All fifteen nonmonomial cubic pencils exclude both weights; norm height gap verified.")


@cache
def relative_primes():
    q = GROUP+1
    circle = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    plus = json.loads((DATA/"degree-4916-relative-orders.json").read_text())
    upper = plus["upper_aurifeuillian_factors"]
    step = 1 << ((N+1)//2)
    lower = [5, 833758517, (q+1-step)//(5*833758517)]
    with gzip.open(DATA/"degree-1229-quadratic-elliptic-primes.json.gz", "rt") as f:
        chain = json.load(f)["trace_minus_two_ecpp"]
    check_ecpp(chain, lower[-1])
    check_ecpp(plus["ecpp_last_factor"], upper[-1], expected_length=26)
    require(all(fmpz(p).is_prime() for p in [*circle, *upper[:-1], *lower[:-1]]),
            "invalid remaining relative prime")
    primes = circle+upper+lower
    require(prod(circle) == q+1 and prod(upper) == q+1+step and prod(lower) == q+1-step and
            prod(primes) == (q+1)*(q*q+1) and len(set(primes)) == len(primes),
            "incomplete quartic relative factorization")
    return primes


def order_checks(backend):
    q = GROUP+1
    cubic = json.loads((DATA/"degree-1229-weighted-cubic-fibres.json").read_text())["relative_primes"]
    for d, (weight, winners) in RECORDS.items():
        for a, b, taps in winners:
            f = from_taps(basis(a, b), taps)
            require(f.bit_count() == weight and f.bit_length() == d*N+1 and
                    native(backend, "irreducible", [mask_line(f)]) == [True], "invalid lift")
        if d not in (3, 4):
            continue
        primes = cubic if d == 3 else relative_primes()
        G = q**d-1
        relative = G//GROUP
        require(gcd(relative, GROUP) == 1 and relative % prod(primes) == 0 and
                len(set(primes)) == len(primes), "invalid relative factors")
        powers = [G, *[G//p for p in [*PRIMES, *primes]], G//(GROUP//KNOWN)]
        if d == 3:
            powers.append(G//(relative//prod(primes)))
        answers = native(backend, "powers", [mask_line(f), " ".join(map(str, [len(powers), *powers]))])
        require(answers == [True]+[False]*(len(powers)-1), "incorrect subgroup projection")
    floor = 306915609028624514345
    require((q+1)*(q*q+1)*KNOWN*floor > 1 << 4041, "order bound failed")
    print("The 57-term lift has index exactly the sparse root index; its order exceeds 2^4041.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    executable = args.backend.resolve()
    order_checks(executable)
    if args.census:
        weight_census(executable)
        cubic_gaps()
