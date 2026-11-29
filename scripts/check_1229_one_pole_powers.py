"""Classify degree-at-most-eight, one-pole maps giving small signed powers.

Build scripts/check_1229_one_pole_powers.cpp with NTL, GMP and OpenMP, then
pass the executable as the positional argument. Alternatively, --receipt FILE
validates saved native output and rechecks its six identities in the fields.
"""

import argparse
import subprocess
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx

from check_1229_frobenius_height import read_supports


N = 1229
HEIGHT = 8
BOUND = 4095
TAPS = (5, 6, 1221)


def expected_hits(taps):
    ring = fmpz_mod_poly_ctx(2)
    x = ring.gen()
    group = (1 << N) - 1
    if any(gcd(group, m) != 1 for m in range(1, BOUND + 1)):
        raise ArithmeticError("a small power can lose a group-order component")
    first = 2*taps.index(TAPS)
    result = []
    for orientation, support in enumerate((TAPS, tuple(N-e for e in reversed(TAPS)))):
        f = x**N + sum((x**e for e in support), ring.one())
        if not f.is_irreducible():
            raise ArithmeticError("exceptional support is reducible")
        chart = (x+1).inverse_mod(f)
        for delta in range(3):
            # u=1/(r+1). Then r^delta*A(r)/(r+1)^8 is this polynomial in u.
            image = sum((x**(8-e)*(x+1)**e for e in (delta, delta+5, delta+6)),
                        ring.zero())
            if orientation:
                # The inverse root uses chart parameter 1+u.
                image = image(x+1)
            mask = sum(int(c) << j for j, c in enumerate(image.coeffs()))
            if image.degree() != HEIGHT or image.derivative().is_zero():
                raise ArithmeticError("incorrect effective height or inseparable image")
            exponent = 1221 + delta
            shift = (exponent & -exponent).bit_length() - 1
            power = x.pow_mod(exponent, f)
            if orientation:
                power = power.inverse_mod(f)
            if image.compose_mod(chart, f) != power:
                raise ArithmeticError("one-pole identity fails in the sparse field")
            odd = exponent >> shift
            result.append((first + orientation, 1, mask, -odd if orientation else odd, shift))
    return sorted(result)


def verify(output, taps):
    lines = output.splitlines()
    # Nonzero derivative means at least one of the odd exponent bits is set.
    odd_bits = sum(1 << j for j in range(1, HEIGHT+1, 2))
    maps = [m for m in range(2, 1 << (HEIGHT+1)) if m & odd_bits]
    rows = 2*len(taps)
    if len(maps) != 480 or rows != 639166:
        raise ArithmeticError("incorrect map or support count")
    if not lines or lines[-1] != f"TOTAL {rows} {len(maps)} 18332":
        raise ArithmeticError("unexpected native totals or incomplete census")
    actual = [tuple(map(int, line.split())) for line in lines[:-1]]
    if actual != expected_hits(taps):
        raise ArithmeticError("native hit list disagrees with the six exact field identities")
    nonmonomials = sum(bool(m & (m-1)) for m in maps)
    comparisons = rows * (nonmonomials + len(maps)) * (BOUND+1)
    print(f"{comparisons:,} signed-power comparisons; 18,332 trace candidates and six exact matches.")
    for row in actual:
        print(*row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("backend", type=Path, nargs="?", help="run the complete native census")
    source.add_argument("--receipt", type=Path, help="validate previously saved native output")
    args = parser.parse_args()
    taps = read_supports()
    if args.receipt:
        output = args.receipt.read_text()
    else:
        payload = "".join(f"{a} {b} {c}\n" for a, b, c in taps)
        output = subprocess.run([args.backend.resolve()], input=payload, capture_output=True,
                                text=True, check=True).stdout
    verify(output, taps)


if __name__ == "__main__":
    main()
