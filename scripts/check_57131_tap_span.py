"""Verify the least possible largest interior tap at degree 57131.

Run with --cuda for batched squaring or use FLINT for a CPU-only replay.
"""

import argparse
from itertools import islice
from math import comb, isqrt

from check_66981_tap_span import CudaPowers, flint_powers, sieve


N = 57131
LIMIT = 35
WITNESS = (2, 18, 35)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cuda", action="store_true", help="use the batched CUDA squaring backend")
    args = parser.parse_args()
    powers = CudaPowers() if args.cuda else flint_powers
    if any(N % k == 0 for k in range(2, isqrt(N) + 1)):
        raise ArithmeticError("the degree must be prime")
    total = comb(LIMIT, 3)
    taps = sieve(N, LIMIT)
    matches = []
    rows = iter(taps)
    while batch := list(islice(rows, 512)):
        residues = powers(N, batch, [2] * len(batch), N)
        matches.extend(t for t, r in zip(batch, residues, strict=True) if r == 2)
    if matches != [WITNESS]:
        raise ArithmeticError(f"unexpected degree-{N} irreducible supports: {matches}")
    print(f"Of {total} supports through tap {LIMIT}, {len(taps)} passed the degree-eight divisor sieve.")
    print(f"Exactly one has X^(2^{N}) = X, at taps {WITNESS}.")


if __name__ == "__main__":
    main()
