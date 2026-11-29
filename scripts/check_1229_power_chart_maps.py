"""Replay the separable height-48 maps between odd powers of sparse roots.

The default reconstructs every reported map from the complete support census.
With --backend, also repeat the two exhaustive finite-field searches using
the companion C++17 executable linked with NTL, GMP and OpenMP.
"""
import argparse
from collections import Counter
import subprocess
from pathlib import Path

from check_1229_frobenius_height import read_supports


HEIGHT = 48
DEGREE = 1229


def band_map(support, u, exponent):
    """Return the fraction when shifting f gives A(X^u) + X^e B(X^u)."""
    low, high = [], []
    for tap in support:
        if tap % u == 0:
            low.append(tap // u)
        elif (tap - exponent) % u == 0:
            high.append((tap - exponent) // u)
        else:
            return None
    offset = min(low + high)
    if not low or not high or max(low + high) - offset > HEIGHT:
        return None
    return tuple(sum(1 << (i - offset) for i in band) for band in (low, high))


def expand(mask, u):
    return sum(1 << (u*i) for i in range(mask.bit_length()) if mask >> i & 1)


def expected(taps):
    rows = []
    for a, b, c in taps:
        support = (0, a, b, c, DEGREE)
        for u, v, k in ((5, 1, 10), (3, 5, 8)):
            exponent = v << k
            result = band_map(support, u, exponent)
            if result is None:
                continue
            numerator, denominator = result
            relation = expand(numerator, u) ^ (expand(denominator, u) << exponent)
            monomial = relation & -relation
            if relation != monomial * sum(1 << i for i in support):
                raise ArithmeticError("map failed the original polynomial identity")
            rows.append((a, b, c, v, k, u, numerator, denominator))
    counts = Counter((v, k, u) for a,b,c,v,k,u,A,B in rows)
    if counts != {(1, 10, 5): 177, (5, 8, 3): 32}:
        raise ArithmeticError("incorrect band-map distribution")
    minimum = min(max(row[-2:]).bit_length() - 1 for row in rows)
    minimizers = [row for row in rows if max(row[-2:]).bit_length() - 1 == minimum]
    if minimum != 24 or minimizers != [(3, 1211, 1214, 5, 8, 3, 25165824, 67)]:
        raise ArithmeticError("incorrect minimum-height map")
    return sorted(rows)


def verify_output(raw, wanted, count):
    lines = raw.splitlines()
    if not lines or lines.pop() != f"TOTAL {count}":
        raise ArithmeticError("incomplete field census")
    records = sorted(tuple(map(int, line.split())) for line in lines)
    if records != wanted:
        raise ArithmeticError("finite-field census differs from the monomial identities")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    args = parser.parse_args()
    taps = read_supports()
    wanted = expected(taps)
    print(f"Verified {len(wanted)} polynomial identities. The least height is 24.")
    if args.backend:
        payload = "".join(f"{a} {b} {c}\n" for a, b, c in taps)
        for mode, hits in (("cross", wanted), ("self", [])):
            done = subprocess.run([args.backend.resolve(), mode], input=payload,
                                  text=True, stdout=subprocess.PIPE, check=True)
            verify_output(done.stdout, hits, len(taps))
            print(f"Verified the {mode} census for all {len(taps)} reciprocal pairs.")


if __name__ == "__main__":
    main()
