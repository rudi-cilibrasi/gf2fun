"""Check the 116-power bound and 773 trillion successive pairwise covers.

Use --census with the projection file from check_1229_projection_classes.cpp
or --generate with that compiled executable to recompute the occupancy bounds.
"""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import file_digest
import json
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_projection_classes import DATA, ONE, generate, read_records, support_table
from check_1229_uniform_order_348 import (
    D, FIELD, FLOOR, GROUP, KNOWN, M, N, P, Q, R, S, floor_root, require, sumset,
)

LENGTH = 773 * 10**12
ROOTS = 785535014
OCCUPANCIES = (21636, 17120)


def census(path):
    expected = json.loads((DATA / "degree-1229-sparse-norm-prime-orbits.json").read_text())
    with path.open("rb") as source:
        require(file_digest(source, "sha256").hexdigest() ==
                expected["small_prime_inputs_sha256"]["sparse_census"], "wrong projection file")
    rows, cols = Counter(), Counter()
    for _, u, v, _ in read_records(path, 319583, 4):
        rows[u] += 1
        cols[v] += 1
    require(rows.pop(ONE) == 5 and cols.pop(ONE) == 6 and len(rows) == 15 and len(cols) == 19,
            "unexpected small projections")
    require((max(rows.values()), max(cols.values())) == OCCUPANCIES, "occupancies differ")
    print("Verified both orbit occupancy maxima.")


def seven(m):
    v = sumset(m, 6)
    return floor_root(v**20*m*GROUP//(GROUP+(v-1)*(m-1)), 20)


def basis():
    def pivot(v):
        return v*M*GROUP//(GROUP+(v-1)*(M-1))
    six = sumset(M, 6)
    require(seven(M) > 2**713 and pivot(seven(M))**3*pivot(six)*M**2 > FIELD**4,
            "insufficient invariant sets")
    require(26 + 3*30 == 116, "summand count")
    print("116 powers suffice for every target.")


def covers():
    size = seven(M)
    epsilon = Fraction(46, 10**9)
    require((Fraction(2*FIELD, M*M)+3*(isqrt(FIELD)+1))/size < epsilon**4,
            "character error")
    d = ROOTS+1
    lost = Fraction(1, size)+13*(Fraction(d, FLOOR)+(isqrt(d)+1)*epsilon)
    orbit = Fraction(2*N, Q)-(isqrt(2*N)+1)*epsilon
    fraction = Fraction(35, 1000*Q)
    require(lost < Fraction(17, 1000) and (orbit-lost)/Q > fraction
            and (1-lost)*Fraction(2*N, P*Q) > fraction, "small-prime lift")
    require(max(2*(20-1), 2*(2*11-1)-1) == 41 and ROOTS == 639166*N, "family sizes")
    forbidden = 41*sum(OCCUPANCIES)+1
    left = FLOOR-LENGTH*forbidden
    require(forbidden == 1588997 and left > 0 and LENGTH < FLOOR, "residue budget")
    double = Fraction(comb(13, 2)*LENGTH*ROOTS*22**2, left**2)
    require(double < Fraction(1, 10**6), "two active primes")
    keep = (1-Fraction(d, R))*(1-Fraction(d, S))*(1-double)
    minimum = FIELD
    for a in range(14):
        # If just one prime is active, either the order on C is prime
        # and at least D (exceptional case), or it is at least FLOOR^2.
        cases = [(size, FLOOR)]
        if a == 1:
            cases = [(size, D), (seven(KNOWN*FLOOR), FLOOR),
                     (sumset(KNOWN//Q*FLOOR**2, 6), FLOOR)]
        if a >= 2:
            cases = [(sumset(KNOWN//Q*FLOOR**a, 6), FLOOR)]
        for v, bound in cases:
            count = v*fraction*keep*(1-Fraction(LENGTH*forbidden, bound))**a
            minimum = min(minimum, count)
    print(f"Guaranteed starts exceed 2^{int(minimum).bit_length()-1}.")
    require(minimum > 2**693, "insufficient starts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--census", type=Path)
    group.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"census.bin"
            rows = support_table()
            generate(args.generate.resolve(), "census", f"{len(rows)}\n"+"".join(
                f"{a} {b} {c}\n" for a, b, c, _ in rows), path)
            census(path)
    if args.census:
        census(args.census)
    basis()
    covers()
