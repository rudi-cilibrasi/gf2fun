"""Replay the rational bounds for primitive translates of sparse conjugacy classes."""

import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

from check_degree_1229 import COFACTOR, PRIMES, N


def floor_root(value, degree):
    """Integer lower endpoint for the positive degree-th root."""
    lo, hi = 0, 1 << ((value.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return hi if hi**degree == value else lo


def bounds(order_bits, terms, floor):
    q, m = 1 << N, 1 << order_bits
    # Six H-summands from the ratio-set argument, then Plünnecke for five.
    six = Fraction(m * m * (q - 1), q - 1 + (m - 1) ** 2)
    if terms == 6:
        size = int(six)
    elif terms == 5:
        size = floor_root(int(m * six**4), 5)
    else:
        raise ValueError("expected five or six summands")

    fourth = (Fraction(2 * q, m * m) + 3 * (isqrt(q) + 1)) / size
    scale = 10**24
    error = Fraction(isqrt(isqrt(int(fourth * scale**4))) + 1, scale)
    assert error**4 > fourth
    reciprocal_primes = sum(Fraction(1, p) for p in PRIMES) + Fraction(13, floor + 1)
    return size, Fraction(1, size) + reciprocal_primes + (len(PRIMES) + 13) * error


def outward(value, places, upper):
    scale = 10**places
    scaled = -(-value * scale // 1) if upper else value * scale // 1
    return f"{scaled // scale}.{scaled % scale:0{places}d}"


def main():
    data = Path(__file__).resolve().parents[1] / "data"
    floor = int(
        json.loads((data / "degree-1229-prime-pair-front.json").read_text())["extension"]["floor"]
    )
    assert floor == 306915609028624514345 and (floor + 1) ** 14 > COFACTOR
    cases = [
        # bits, summands, supported number of offsets, offsets for the count,
        # lower simultaneous proportion, lower count as a power of two.
        (341, 6, 4261, 2 * N, Fraction(42, 100), 680),
        (354, 6, 19766, 2 * N, Fraction(7, 8), 707),
        (354, 5, 2, 2, Fraction(12, 100), 634),
    ]
    for bits, terms, capacity, offsets, proportion, count_bits in cases:
        size, bad = bounds(bits, terms, floor)
        assert capacity * bad < 1 and (capacity + 1) * bad >= 1
        good = 1 - offsets * bad
        assert good > proportion and good * size > 1 << count_bits
        print(
            f"|H| > 2^{bits}, {terms} summands: {capacity} prescribed offsets, "
            f"bad fraction < {outward(bad, 11, True)}, simultaneous fraction > {outward(good, 9, False)} "
            f"for {offsets} offsets ({count_bits} bits of distinct translates)."
        )


if __name__ == "__main__":
    main()
