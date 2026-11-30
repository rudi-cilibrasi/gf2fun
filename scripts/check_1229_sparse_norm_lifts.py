"""Verify the minimum-weight norm pullbacks in relative degrees 2, 3, 4, 5.

Build check_1229_sparse_norm_lifts.cpp with C++17, NTL and GMP and provide
the executable path. --census replays the four exhaustive weight minima
and the lower bounds for rational norm height.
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

from check_1229_elliptic_monomial_graphs import exponents, projective_images
from check_1229_frobenius_height import read_supports
from check_1229_quadratic_elliptic_cardinalities import check_ecpp
from check_1229_reciprocal_lifts import lifts
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_scalar_order_bound import gcd_poly
from check_three_point_sparse_pullbacks import mask_polynomial, require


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
    return [sum(((v >> j) & 1) << i for i, v in enumerate(checks)) for j in range(width+1)]


def check_norm_gaps(backend):
    for d in (3, 4, 5):
        n = d*N
        count = 0
        for a, b in pencils(d):
            if (a, b) == (1 << d, 1):
                continue
            if d != 3:
                if b % 2 == 0 or all(i % 2 == 0 for i in exponents(a | b)):
                    continue
            count += 1
            signatures = parity_tests(basis(a, b), n)
            # Repeated tap positions in this test can only enlarge the trial set.
            lines = [" ".join(map(str, [n, *signatures]))]
            require(native(backend, "incidence", lines) == [False], "possible sparse pullback")
        require(count == {3: 15, 4: 40, 5: 170}[d], "missing pencil")
        print("Relative degree", d, "excluded pencils", count, flush=True)
    for d, threshold in ((2, 50), (3, 20), (4, 14), (5, 13)):
        e = threshold-1
        require(comb(e, d)+comb(e-1, d-1) < N <= comb(e+1, d)+comb(e, d-1),
                "incorrect general norm-height threshold")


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
        if d == 4:
            direct = from_taps(basis(24, 1), (10, 260, 1228))
            images = projective_images(mask_polynomial(direct), d*N)
            theta = images[2, 3]
            require(direct.bit_count() == 57 and theta.bit_count() == 147 and
                    images[3, 1].bit_count() == 289, "incorrect quartic projective weights")
            tests = [relative, *[relative//p for p in primes]]
            require(native(backend, "powers", [mask_line(theta), " ".join(map(str, [len(tests), *tests]))])
                    == [True]+[False]*len(primes), "incorrect exact norm-one order")
    circle = GROUP+2
    primes = [p for p in relative_primes() if circle % p == 0]
    f, _ = lifts((1, 512, 1227))
    powers = [circle, *[circle//p for p in primes]]
    require(native(backend, "powers", [mask_line(f), " ".join(map(str, [len(powers), *powers]))])
            == [True]+[False]*len(primes), "wrong cubic tower seed")
    floor = 306915609028624514345
    require((q+1)*(q*q+1)*KNOWN*floor > 1 << 4041, "order bound failed")
    print("The 57-term lift has index exactly the sparse root index; its order exceeds 2^4041.")


def upper_circle(backend):
    m = 2*N
    candidates = [sum(1 << i for i in (0, m, 2*m))]
    for j in range(1, m):
        candidates.append(sum(1 << i for i in (0, m-j, m, m+j, 2*m)))
    passed = native(backend, "irreducible", [mask_line(f) for f in candidates])
    winners = [j for j, ok in enumerate(passed) if ok]
    require(len(passed) == m and winners == [773, 1423, 1997], "upper circle census failed")
    total = (GROUP+1)**2+1
    primes = [p for p in relative_primes() if total % p == 0]
    for j, index in ((773, 5), (1423, 1), (1997, 1)):
        order = total//index
        powers = [order, *[order//p for p in primes if order % p == 0]]
        require(native(backend, "powers", [mask_line(candidates[j]),
                                          " ".join(map(str, [len(powers), *powers]))])
                == [True]+[False]*(len(powers)-1), "wrong sparse circle order")
    print("Two pentanomials generate the full upper circle; the third has index five.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    executable = args.backend.resolve()
    order_checks(executable)
    if args.census:
        upper_circle(executable)
        weight_census(executable)
        check_norm_gaps(executable)
