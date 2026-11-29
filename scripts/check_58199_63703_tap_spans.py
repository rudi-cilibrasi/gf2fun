"""Exhaust short pentanomial supports and every reciprocal trinomial class in two prime degrees."""

import argparse
import json
import sys
from array import array
from itertools import islice
from math import comb, gcd, isqrt
from pathlib import Path
import subprocess

from flint import fmpz

from check_66981_tap_span import CudaPowers, flint_powers, sieve


# The multiplicative cycle is verified below in every field actually used.
FIELD_MODELS = (0, 0, 0x7, 0xB, 0x13, 0x25, 0x43, 0x83, 0x11D, 0x211,
                0x409, 0x805, 0x1053, 0x201B, 0x402B, 0x8003, 0x1002D,
                0x20009, 0x40027, 0x80027, 0x100009, 0x200005)
WITNESSES = {58199: (15, 38, 45), 63703: (10, 13, 24)}


def trinomial_candidates(n):
    """Exclude every tap for which the trinomial has a root of degree at most 21."""
    excluded = bytearray(n // 2 + 1)
    for degree, model in enumerate(FIELD_MODELS[2:], 2):
        size = 1 << degree
        period = size - 1
        powers = array("I", [0]) * period
        logs = array("I", [period]) * size
        value = 1
        for i in range(period):
            if not value or logs[value] != period:
                raise ArithmeticError("the proposed small-field generator has short order")
            powers[i], logs[value] = value, i
            value <<= 1
            if value & size:
                value ^= model
        if value != 1:
            raise ArithmeticError("small-field generator failed to close")

        visited = bytearray(period)
        for j in range(1, period):
            if visited[j]:
                continue
            conjugate = j
            while not visited[conjugate]:
                visited[conjugate] = 1
                conjugate = 2 * conjugate % period
            target = powers[n * j % period] ^ 1
            if not target:
                continue
            common = gcd(j, period)
            if logs[target] % common:
                continue
            stride = period // common
            start = (logs[target] // common) * pow(j // common, -1, stride) % stride
            first = start or stride
            if first < len(excluded):
                count = (len(excluded) - first + stride - 1) // stride
                excluded[first::stride] = b"\x01" * count

    return [k for k in range(1, len(excluded)) if not excluded[k]]


def frobenius_matches(n, supports, args):
    if args.ntl is not None:
        command = [str(args.ntl.resolve())]
        records = [f"{n} {' '.join(map(str, (0, 0, *t) if len(t) == 1 else t))}" for t in supports]
        output = subprocess.run(command, input="\n".join(records) + "\n", check=True,
                                capture_output=True, text=True).stdout.splitlines()
        if len(output) != len(supports) or any(value not in ("0", "1") for value in output):
            raise ArithmeticError("invalid native irreducibility results")
        return [t for t, fixed in zip(supports, output, strict=True) if fixed == "1"]
    powers = CudaPowers() if args.cuda else flint_powers
    iterator = iter(supports)
    hits = []
    while batch := list(islice(iterator, 512)):
        # The CUDA kernel expects three tap lanes; two zero lanes cancel.
        # FLINT constructs the actual polynomial using its distinct support.
        rows = [(0, 0, t[0]) if args.cuda and len(t) == 1 else t for t in batch]
        residues = powers(n, rows, [2] * len(batch), n)
        hits.extend(t for t, value in zip(batch, residues, strict=True) if value == 2)
    return hits


def check_orders(n, row, args):
    factors = row["order_factors"]
    group = (1 << n) - 1
    if len(factors) != 2 or factors[0] >= factors[1] or factors[0] * factors[1] != group:
        raise ArithmeticError("field-order factorization does not match the degree")
    if not fmpz(factors[0]).is_prime():
        raise ArithmeticError("small order factor is composite")
    supports = [tuple(row["taps"]), *map(tuple, row.get("additional_taps", []))]
    padded = [(0, 0, t[0]) if len(t) == 1 else t for t in supports]
    if args.ntl is not None:
        records = [f"{n} {a} {b} {c} {factors[0]}" for a, b, c in padded]
        output = subprocess.run([str(args.ntl.resolve()), "--orders"],
                                input="\n".join(records) + "\n", check=True,
                                capture_output=True, text=True).stdout.splitlines()
        if output != ["1 1 1"] * len(supports):
            raise ArithmeticError(f"irreducibility or prime-index power failed for {n}: {output}")
    else:
        powers = CudaPowers() if args.cuda else flint_powers
        rows = padded if args.cuda else supports
        if powers(n, rows, [2] * len(rows), n) != [2] * len(rows):
            raise ArithmeticError("full Frobenius test failed")
        for p in factors:
            exponent = group // p
            residues = powers(n, rows, [1] * len(rows), exponent.bit_length(), [exponent] * len(rows))
            if 1 in residues:
                raise ArithmeticError(f"a listed support failed the index-{p} test")
    print(f"Degree {n}: {len(supports)} supports passed irreducibility and both order tests.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, choices=sorted(WITNESSES), action="append")
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--cuda", action="store_true", help="use the batched CUDA Frobenius backend")
    backend.add_argument("--ntl", type=Path, help="compiled check_large_prime_degree_supports.cpp")
    parser.add_argument("--orders-only", action="store_true",
                        help="check only the table supports and their prime-index powers")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    if args.cuda:
        controls = [(7,), (125,), (3, 81, 124)]
        padded = [(0, 0, t[0]) if len(t) == 1 else t for t in controls]
        start = [1 << 206, (1 << 250) + 3, 1 << 64]
        powers = [(1 << 400) - 9, 7, 1 << 211]
        if CudaPowers()(251, padded, start, 400, powers) != flint_powers(251, controls, start, 400, powers):
            raise ArithmeticError("small-field FLINT control for the CUDA powers failed")
    table = Path(__file__).resolve().parents[1] / "data" / "degrees-58199-63703-orders.json"
    rows = json.loads(table.read_text())
    for n in args.degree or sorted(WITNESSES):
        if n % 8 != 7 or any(n % k == 0 for k in range(2, isqrt(n) + 1)):
            raise ArithmeticError("the fixed prime-degree hypotheses failed")
        check_orders(n, rows[str(n)], args)
        if args.orders_only:
            continue
        limit = WITNESSES[n][-1]
        short = sieve(n, limit)
        penta = frobenius_matches(n, short, args)
        if penta != [WITNESSES[n]]:
            raise ArithmeticError(f"unexpected short pentanomials in degree {n}: {penta}")
        seeds = [(k,) for k in trinomial_candidates(n)]
        tri = [t[0] for t in frobenius_matches(n, seeds, args)]
        table_taps = [t[0] for t in rows[str(n)]["additional_taps"] if len(t) == 1]
        if tri != table_taps:
            raise ArithmeticError(f"trinomial census differs from the table in degree {n}: {tri}")
        print(f"Degree {n}: {len(short)}/{comb(limit, 3)} short pentanomial supports "
              f"and {len(seeds)}/{n//2} reciprocal trinomial classes survived the sieves.")
        print(f"Irreducible pentanomial taps {penta}; irreducible trinomial taps {tri}.")


if __name__ == "__main__":
    main()
