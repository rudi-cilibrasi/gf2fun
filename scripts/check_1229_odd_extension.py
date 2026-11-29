"""Verify the odd-extension subline obstruction and its three explicit mixed-degree relations.

Run with uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/check_1229_odd_extension.py.
Pass an executable built from check_1229_odd_extension.cpp with NTL to also replay the field identities.
"""

import argparse
import subprocess
from collections import Counter
from math import gcd, isqrt, lcm
from pathlib import Path

from check_1229_factor_base_orders import ISOGENY_LOGS, read_logs
from check_1229_octic_norms import fixed_masks
from check_1229_power_images import split_log_table


AMBIENT = 1329227995784915872903807060280344603
MATRICES = {
    0x15F: (1, 1277598640840088024576584997499601654, 1185814554056124356032547268569282207,
            855596364699492519054159433809238078),
    0x14175FF6B27: (1, 65153420939806797827180879693903300, 850334644019499397981714004807443424,
                    122157644248072716783583548071517327),
    0x1100C6D95F5: (1, 1308863245911838696454018199737295330, 392821557704573731689211004758142744,
                    1273348144794236289027956388417645443),
}


def prime_divisors(n):
    return [p for p in range(2, n+1) if n % p == 0 and all(p % i for i in range(2, isqrt(p)+1))]


def compatible_source(mask, h, e):
    """Test dependence of 1, alpha, alpha^1024, alpha^1025 over the degree-e field."""
    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            b >>= 1
            if a >> h:
                a ^= mask
        return result

    def power(a, n):
        value = 1
        while n:
            if n & 1:
                value = multiply(value, a)
            a = multiply(a, a)
            n >>= 1
        return value

    for candidate in range(2, 1 << h):
        v = power(candidate, (2**h-1)//(2**e-1))
        if len({power(v, 2**i) for i in range(e)}) == e:
            break
    else:
        raise ArithmeticError("finite coefficient field generation failed")
    basis = [power(v, i) for i in range(e)]
    y = power(2, 1024)
    pivots = {}
    for value in (1, 2, y, multiply(2, y)):
        for scalar in basis:
            row = multiply(value, scalar)
            while row and row.bit_length() in pivots:
                row ^= pivots[row.bit_length()]
            if row:
                pivots[row.bit_length()] = row
            else:
                return True
    return False


def check_odd_fields(known):
    if len(known) != 1_304_957 or any(mask in known for mask in MATRICES):
        raise ArithmeticError("unexpected fixed logarithms or already tabulated target")
    constants = {mask.bit_length()-1 for mask in known}
    if len(set().union(*(prime_divisors(d) for d in constants))) != 30:
        raise ArithmeticError("unexpected prime support of the splitting fields")
    others = known - dict(read_logs(ISOGENY_LOGS)).keys()
    counts = Counter(p.bit_length()-1 for p in others)
    eligible = []
    for h, n in counts.items():
        if h % 10 or 20 % h == 0 or (h//gcd(20, h)) % 2 == 0:
            continue
        excluded = sum(2 if (h//p) % 10 == 0 else 1+2**gcd(10, h//p) for p in prime_divisors(h))
        lower = 1025-50-excluded
        for e in range(2, h+1, 2):
            if h % e:
                continue
            order = h//lcm(e, 10)
            if order != 2 and 1023 % order and 1025 % order:
                continue
            if h*n*(lower+2*(e-1)) >= e*lower**2:
                eligible.append((h, e, n))
    if sorted(eligible) != [(30, 2, 180), (50, 2, 114), (60, 4, 72)]:
        raise ArithmeticError("unexpected surviving source fields")
    for h, e, n in sorted(eligible):
        masks = [p for p in others if p.bit_length()-1 == h]
        if any(compatible_source(p, h, e) for p in masks):
            raise ArithmeticError("an eligible point survives the projective source test")
        print(f"Point degree {h}, coefficient degree {e}: all {n} masks excluded.")


def verify_pencils(backend, known):
    modulus = split_log_table()[0]
    lines = [f"{modulus} {AMBIENT}"]
    for target, matrix in MATRICES.items():
        lines.append(" ".join(map(str, (target, *matrix))))
    result = subprocess.run([str(backend.resolve())], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True)
    rows = {target: {} for target in MATRICES}
    for line in result.stdout.splitlines():
        parent, child, source, residual = map(int, line.split())
        if child in rows[parent] or child in known or child.bit_length()-1 != 60:
            raise ArithmeticError("repeated, already tabulated or wrong-degree norm")
        rows[parent][child] = source, residual
    for parent, weights in rows.items():
        if Counter(weights.values()) != {(1, 0): 1025, (0, 1): 4}:
            raise ArithmeticError("incorrect split source or cofactor")
        print(f"Mask {parent:#x}: verified norm identity with 1,029 distinct relative cubics.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", nargs="?", type=Path)
    args = parser.parse_args()
    known = fixed_masks()
    check_odd_fields(known)
    if args.backend:
        verify_pencils(args.backend, known)
