"""Replay the complete degree-64 fibre classification with a compiled histogram backend.

Compile scripts/check_1229_q256_fibre_histogram.cpp with c++ -O3 -std=c++17.
Run this script with the resulting executable as its argument. Requires python-flint.
"""

import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess

from check_1229_cubic_constant_descent import field_context
from check_1229_q256_fibre_counts import MODULI, power_sums, weil_numerator
from check_factor_base import polynomial


def subset_coefficient(cycles):
    """Number of invariant three-element sets in this permutation."""
    return sum(sum(part) == 3 for size in (1, 2, 3) for part in combinations(cycles, size))


def triple_boundary(degree):
    """Inertia at 1 exchanges two sheets. Frobenius cycles the four simple sheets."""
    triples = set(combinations(range(6), 3))
    interchange = [1, 0, 2, 3, 4, 5]
    frobenius = [0, 1, 3, 4, 5, 2]
    fixed = 3  # The three subset orbits over infinity are rational.
    while triples:
        x = next(iter(triples))
        orbit = {x, tuple(sorted(interchange[i] for i in x))}
        triples -= orbit
        for _ in range(degree):
            x = tuple(sorted(frobenius[i] for i in x))
        fixed += x in orbit
    return fixed


def triple_zeta():
    counts = []
    parity_candidates = {(b, d) for b in (0, 1) for d in (0, 1)}
    small_types = {}
    for n in range(1, 9):
        field, ring = field_context(n, MODULI[n-1])
        t = ring.gen()
        types = Counter()
        for i in range(1 << n):
            y = field([(i >> j) & 1 for j in range(n)])
            if y == 1:
                continue
            compact = t**6 + t**5 + (1+y)*t**2 + t + 1
            factors = compact.factor()[1]
            if any(e != 1 for _, e in factors):
                raise ArithmeticError("unramified fibre has a repeated factor")
            cycles = tuple(sorted(f.degree() for f, _ in factors))
            types[cycles] += 1
            v = 1/(1+y)
            sign = (6-len(cycles)) % 2
            parity_candidates = {(b, d) for b, d in parity_candidates
                                 if int((y+v**3+b*v+d).trace()) == sign}
        small_types[n] = types
        counts.append(triple_boundary(n) + sum(subset_coefficient(c)*k for c, k in types.items()))
    if parity_candidates != {(0, 0)}:
        raise ArithmeticError("ambiguous or incorrect discriminant cover")
    result = weil_numerator(counts, 6)
    if result != [1, 0, 3, -2, 6, -4, 16, -8, 24, -16, 48, 0, 64]:
        raise ArithmeticError("unexpected three-subset zeta function")
    return result, small_types


def reconstruct_types(histogram, two_cycles, triples):
    """Resolve the four fixed-point-free classes using the two extra point counts."""
    singleton_classes = ((1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 3),
                         (1, 1, 4), (1, 1, 2, 2), (1, 5), (1, 2, 3))
    types = Counter({c: histogram[(6-len(c)) % 2][c.count(1)] for c in singleton_classes})
    triple_residual = triples - sum(subset_coefficient(c)*n for c, n in types.items())
    types[3, 3], remainder = divmod(triple_residual, 2)
    if remainder:
        raise ArithmeticError("inconsistent three-subset count")
    types[2, 4] = histogram[0][0] - types[3, 3]
    two_residual = two_cycles - sum(c.count(2)*n for c, n in types.items())
    types[2, 2, 2], remainder = divmod(two_residual, 3)
    if remainder:
        raise ArithmeticError("inconsistent two-cycle count")
    types[6,] = histogram[1][0] - types[2, 2, 2]
    if min(types.values()) < 0 or sum(types.values()) != sum(map(sum, histogram)):
        raise ArithmeticError("invalid conjugacy-class counts")
    return types


def proper_subfields():
    """Return all unramified fibres with a binary image degree properly dividing 32."""
    a, b = polynomial(103), polynomial(4)
    small = Counter()
    direct = 0
    for e in (1, 2, 4, 8, 16):
        for mask in range(1 << e, 2 << e):
            label = polynomial(mask)
            if mask == 3 or label.factor()[1] != [(label, 1)]:
                continue
            f = polynomial(1)
            for j in reversed(range(e)):
                f = f*a + int(label[j])*b**(e-j)
            lengths = []
            for h, power in f.factor()[1]:
                if power != 1 or h.degree() % e:
                    raise ArithmeticError("invalid proper-subfield factor")
                length = h.degree()//e
                copies = gcd(32//e, length)
                lengths.extend([length//copies]*copies)
                direct += h.degree() == 64
            small[tuple(sorted(lengths))] += e
    if direct != 1047 or sum(small.values()) != (1 << 16)-1:
        raise ArithmeticError("unexpected proper-subfield census")
    return small, direct


def main(backend):
    triple, small = triple_zeta()
    ordered = [1, 2, 2, 2, 7, 10, 14, 14, 24, 28, 48, 56, 112, 160, 224, 128, 256, 512, 512]
    unordered = [1, 1, 2, 2, 4, 4, 8]
    for n in (4, 8, 16, 32):
        modulus = MODULI[n-1] if n <= 16 else 0x1000000af
        run = subprocess.run([str(backend.resolve()), str(n), str(modulus)], text=True,
                             check=True, capture_output=True)
        histogram = [list(map(int, line.split())) for line in run.stdout.splitlines()]
        if len(histogram) != 2 or any(len(row) != 7 for row in histogram):
            raise ValueError("invalid parity histogram")
        twice = (1 << n)-2 + power_sums(ordered, n)[n] - 2*power_sums(unordered, n)[n]
        triples = (1 << n)+1 - power_sums(triple, n)[n] - triple_boundary(n)
        if twice % 2:
            raise ArithmeticError("inconsistent ordered conjugate pair count")
        types = reconstruct_types(histogram, twice//2, triples)
        if n in small and types != small[n]:
            raise ArithmeticError("different from direct finite-field factorization")
    subfield, small_direct = proper_subfields()
    images = {}
    for cycles, count in sorted(types.items()):
        full, remainder = divmod(count - subfield[cycles], 32)
        if remainder or full < 0:
            raise ArithmeticError("nonintegral full-degree image count")
        images[cycles] = full
        print(cycles, full)
    total = small_direct + sum(c.count(2)*num for c, num in images.items())
    if total != 67111120:
        raise ArithmeticError("exceptional factor census failed")
    direct = small_direct + images[1, 1, 1, 1, 2]
    if direct != 2797122 or sum(images.values()) != ((1 << 32)-(1 << 16))//32:
        raise ArithmeticError("incorrect full-degree fibre census")
    supported = [(c, n) for c, n in images.items() if 2 in c and max(c) == 2]
    pivots = small_direct + sum(n for _, n in supported)
    covered = small_direct + sum(c.count(2)*n for c, n in supported)
    if (pivots, covered) != (13983804, 27968921):
        raise ArithmeticError("incorrect rank of the distinct fibre equations")
    print(f"{direct:,} direct reductions including {small_direct:,} with smaller image degree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    main(parser.parse_args().backend)
