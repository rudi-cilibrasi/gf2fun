#!/usr/bin/env python3
"""Verify orders and the partition bounds for successive cubic Dickson lifts.

With --backend, also replay the original degree-11061 and 33183 powers with
the C++17 NTL executable built from check_1229_sparse_norm_lifts.cpp.
"""
import argparse
import json
import subprocess
import sys
from itertools import combinations
from math import gcd, prod
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx

from check_product_range import prime_index_powers


DATA = Path(__file__).resolve().parents[1] / "data"
X = fmpz_mod_poly_ctx(2).gen()
D3 = X**3 + X
LAYER_FACTORS = {
    2: (73, 108717772609, 8544591823223503),
    3: (262657, 11481319, 51969356353),
}
FLOOR = 1 << 38


def partition_bounds(m, levels):
    limit = (3**levels - 1) // 2
    coefficients = [0] * (limit + 1)
    # z times the logarithmic derivative of the signed partition series.
    for a in range(1, limit + 1, 2):
        if a % 3:
            for s in range(a, limit + 1, 2*a):
                coefficients[s] += 2*m*a
    series = [1]
    for n in range(1, limit + 1):
        numerator = sum(coefficients[s] * series[n-s] for s in range(1, n+1, 2))
        term, remainder = divmod(numerator, n)
        assert not remainder
        series.append(term)
    return [sum(series[:(3**j-1)//2+1]) for j in range(1, levels+1)]


def signed_controls():
    # Independently enumerate small balls in the exponent group of one
    # completely primitive tower, using both positive and negative a charts.
    for j in (2, 3):
        m, D = 5, 3**j
        H = (D - 1) // 2
        R = 1 << (m * D // 3)
        order = R**2 + R + 1
        choices = []
        for a in range(1, H + 1, 2):
            if a % 3 == 0:
                continue
            sign = 1 if a % 3 == 1 else -1
            indices = range(m) if j == 2 else (0,)
            for i in indices:
                power = next(l for l in range(m * D) if l % m == i
                             and pow(4, l, 3*D) == sign*a % (3*D))
                choices.append((a, pow(4, power, order)))
        residues = set()

        def visit(pos, budget, residue):
            if pos == len(choices):
                assert residue not in residues
                residues.add(residue)
                return
            cost, power = choices[pos]
            for k in range(-(budget // cost), budget // cost + 1):
                visit(pos + 1, budget - abs(k)*cost, (residue + k*power) % order)

        visit(0, H, 0)
        assert len(residues) == partition_bounds(m if j == 2 else 1, j)[-1]


def seed_towers():
    factors = json.loads((DATA / "mersenne-1207-1228-factors.json").read_text())["1215"]
    assert prod(factors) == (1 << 1215) - 1 and all(fmpz(p).is_prime() for p in factors)
    passing = set()
    for taps in combinations(range(1, 5), 3):
        f = X**5 + 1 + sum(X**i for i in taps)
        assert f.is_irreducible()
        seed = f
        # Exact order of a torus preimage of the seed; check using Dickson
        # traces without embedding into a larger field.
        traces = [0*X, X]
        for _ in range(2, 34):
            traces.append((X*traces[-1] + traces[-2]) % seed)
        circle = next((i for i in range(1, 34) if not traces[i]), None)
        for j, weight in enumerate((5, 7, 17, 25, 65, 69)):
            n = f.degree()
            if not f.is_irreducible():
                expected = {(1, 2, 4): [5, 5, 5], (2, 3, 4): [5, 10]}
                assert j == 1 and sorted(p.degree() for p, e in f.factor()[1]
                                         for _ in range(e)) == expected[taps]
                break
            assert n == 5*3**j and sum(map(int, f.coeffs())) == weight
            G = (1 << n) - 1
            pp = sorted({p for p in factors if G % p == 0})
            assert X.pow_mod(G, f) == 1
            assert all(power != 1 for _, power in prime_index_powers(X, G, pp, f))
            f = f(D3)
        else:
            assert circle == 33
            passing.add(taps)
    assert passing == {(1, 2, 3), (1, 3, 4)}
    print("Both degree-five pentanomial towers are primitive through degree 1215.")


def large_controls(backend):
    sys.set_int_max_str_digits(0)
    f = X**1229 + X**1227 + X**512 + X + 1
    for j in range(1, 4):
        f = f(D3)
        if j not in LAYER_FACTORS:
            continue
        n = f.degree()
        R = 1 << (n // 3)
        G = (1 << n) - 1
        size = R*R + R + 1
        pp = LAYER_FACTORS[j]
        known = prod(pp)
        remainder, excess = divmod(size, known)
        assert not excess and all(fmpz(p).is_prime() for p in pp)
        assert gcd(remainder, 3 * known * ((1 << 3**j) - 1)) == 1
        assert gcd(size, R - 1) == 1
        for k in range(1, (FLOOR-1)//(2*n) + 1):
            candidate = 2*n*k + 1
            if pow(2, n, candidate) == 1:
                assert remainder % candidate != 0
        taps = [i for i, c in enumerate(f.coeffs()) if c]
        assert len(taps) == {2: 905, 3: 2857}[j]
        if backend:
            exponents = [G] + [G//p for p in pp] + [G//remainder]
            row = [len(taps), *taps, len(exponents), *exponents]
            result = subprocess.run([str(backend), "powers"], text=True,
                                    input=" ".join(map(str, row))+"\n",
                                    capture_output=True, check=True)
            assert result.stdout.split() == ["1", "0", "0", "0", "0"]
        scope = "and original-field powers" if backend else "(integer data only)"
        print(f"Degree {n}: {len(taps)} terms, factor floor {FLOOR} {scope}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    args = parser.parse_args()
    ball = partition_bounds(1229, 7)
    assert ball[:2] == [2459, 1523434823721]
    bits = [n.bit_length() - 1 for n in ball]
    assert bits == [11, 40, 113, 291, 695, 1526, 2965]
    print("Lower bounds on fresh component orders (floor log2):", bits)
    seed_towers()
    signed_controls()
    large_controls(args.backend.resolve() if args.backend else None)
    print("PASS")


if __name__ == "__main__":
    main()
