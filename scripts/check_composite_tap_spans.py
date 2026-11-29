"""Verify the least largest interior tap in the additional composite-degree table."""

import argparse
import json
import subprocess
from itertools import islice
from math import comb, prod
from pathlib import Path

from flint import fmpz

from check_66981_tap_span import CudaPowers, flint_powers, sieve
from check_factor_base import modulus, polynomial
from check_product_range import prime_index_powers


TABLE = Path(__file__).resolve().parents[1] / "data" / "additional-composite-order-witnesses.json"


def rabin_supports(n, bound, powers):
    proper = [n // int(q) for q, _ in fmpz(n).factor()]
    x = polynomial(2)
    rows = iter(sieve(n, bound))
    while batch := list(islice(rows, 512)):
        residues = powers(n, batch, [2] * len(batch), n)
        for taps, residue in zip(batch, residues, strict=True):
            if residue == 2:
                f = modulus(n, taps)
                if all((x.pow_mod(1 << d, f) + x).gcd(f) == 1 for d in proper):
                    yield taps


def ntl_supports(n, bound, executable):
    result = subprocess.run([executable, str(n), "3", str(bound), "--all"], text=True,
                            capture_output=True, check=True)
    for line in result.stdout.splitlines():
        degree, a, b, c = map(int, line.split(","))
        if degree != n or not 0 < a < b < c <= bound:
            raise ValueError(f"invalid NTL census row: {line}")
        yield (a, b, c)


def check(n, row, powers, ntl):
    claimed = sorted(map(tuple, row["least_pentanomial_taps"]))
    if not claimed or any(len(t) != 3 or not 0 < t[0] < t[1] < t[2] < n for t in claimed):
        raise ValueError(f"invalid pentanomial in degree {n}")
    bound = claimed[0][2]
    factors = row["order_factors"]
    order = (1 << n) - 1
    if prod(factors) != order:
        raise ValueError(f"incorrect factor product in degree {n}")
    primes = sorted(set(factors))
    x = polynomial(2)
    found = []
    candidates = list(ntl_supports(n, bound, ntl) if ntl else rabin_supports(n, bound, powers))
    for taps in candidates:
        f = modulus(n, taps)
        if all(value != 1 for _, value in prime_index_powers(x, order, primes, f)):
            found.append(taps)
    if sorted(found) != claimed or any(t[2] != bound for t in found):
        raise ArithmeticError(f"incorrect minimal supports in degree {n}: {found}")
    print(f"Degree {n}, {comb(bound, 3)} supports through tap {bound}, "
          f"{len(candidates)} irreducible, {len(found)} primitive: {found}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--cuda", action="store_true", help="use CUDA for the batched Frobenius test")
    backend.add_argument("--ntl", help="compiled scripts/search_low_pentanomials.cpp for a fast CPU census")
    parser.add_argument("--degree", type=int, help="check only the selected degree")
    args = parser.parse_args()
    rows = json.loads(TABLE.read_text())
    if args.degree is not None:
        key = str(args.degree)
        if key not in rows:
            parser.error("degree is absent from the table")
        rows = {key: rows[key]}
    powers = CudaPowers() if args.cuda else flint_powers
    for degree, row in rows.items():
        check(int(degree), row, powers, args.ntl)


if __name__ == "__main__":
    main()
