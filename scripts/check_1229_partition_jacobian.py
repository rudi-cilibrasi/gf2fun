"""Replay the genus-six Kummer model and its Jacobian order exclusions.

Requires python-flint 0.9.0. The default includes the 2^32 extension bound.
Use --curve-only for just the model, point counts and base-field order gcd.
"""

import argparse
from itertools import islice
from math import gcd

from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx

from check_degree_1229 import COFACTOR, GROUP, N


WIDTH = 1 << 16
CONTROL = 46703
EXPECTED_PRODUCT = int(
    "118598168372562453667366975891499568844243804088596682284835622770149251701804971139"
    "085615248869750816536702041698645440465899065089752833019732740920851217183687007842"
    "747794166916403100594882157469089138796979578609047775732254788248953200845175958884"
    "348449122965395030416287665324070732"
)


def curve_data():
    x = fmpz_mod_poly_ctx(2).gen()
    a = x**6 + x**5 + 1
    f = x**1229 + x**1221 + x**6 + x**5 + 1
    rhs = (x + 1)*a
    assert a.is_irreducible() and f.is_irreducible()
    assert f == x**1221*(x+1)**8 + a and rhs == x**7+x**5+x+1
    assert rhs.gcd(rhs.derivative()) == 1
    w = x**407*(x+1)**3
    assert (w**3-rhs) % f == 0

    counts, powers, coeffs = [], [], [1]
    for j in range(1, 13):
        q = 1 << j
        if j % 2:
            # Cubing permutes the field. The smooth model has one point at infinity.
            count = q + 1
        else:
            field = fq_default_ctx(2, j)
            count = 1
            for mask in range(q):
                z = field([(mask >> i) & 1 for i in range(j)])
                value = z**7 + z**5 + z + 1
                if value.is_zero():
                    count += 1
                elif (value**((q-1)//3)).is_one():
                    count += 3
        counts.append(count)
        powers.append(q+1-count)
        numerator = -sum(coeffs[j-i]*powers[i-1] for i in range(1, j+1))
        cj, residue = divmod(numerator, j)
        assert residue == 0
        coeffs.append(cj)
    assert counts == [3, 5, 9, 17, 33, 125, 129, 257, 513, 1025, 2049, 4265]
    assert coeffs == [1, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 64]
    return counts


def lucas_sequence(trace, determinant, modulus, length):
    """Power sums of the two roots of T^2-trace*T+determinant."""
    previous, current = fmpz(2), fmpz(trace)
    for _ in range(length):
        yield previous
        previous, current = current, (trace*current-determinant*previous) % modulus


def lucas_at(trace, determinant, modulus, index):
    values = lucas_sequence(trace, determinant, modulus, index + 1)
    return next(islice(values, index, None))


def extension_product(trace, modulus):
    ring = fmpz_mod_poly_ctx(modulus)
    factors = [ring([-v, 1]) for v in lucas_sequence(trace, 1, modulus, WIDTH)]
    while len(factors) > 1:
        factors = [factors[i]*factors[i+1] for i in range(0, len(factors), 2)]
    stride_trace = lucas_at(trace, 1, modulus, WIDTH)
    giants = list(lucas_sequence(stride_trace, 1, modulus, WIDTH+1))[1:]
    product = fmpz(1)
    for value in factors[0].multipoint_evaluate(giants):
        product = (product*int(value)) % modulus
    return int(product)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--curve-only", action="store_true")
    args = parser.parse_args()
    counts = curve_data()
    # Modulo GROUP the determinant of the n-th powers is 64^n = 1.
    trace = lucas_at(-10, 64, GROUP, N)
    assert pow(64, N, GROUP) == 1 and gcd(int(2-trace), GROUP) == CONTROL
    print("Smooth point counts:", *counts)
    print("Frobenius polynomial T^12+10T^6+64; base-field order gcd 46703.")
    if not args.curve_only:
        modulus = fmpz(CONTROL*COFACTOR)
        assert GROUP % modulus == 0 and gcd(CONTROL, COFACTOR) == 1
        product = extension_product(trace % modulus, modulus)
        assert product == EXPECTED_PRODUCT and gcd(product, modulus) == CONTROL
        print("No cofactor torsion through relative extension degree", WIDTH**2)


if __name__ == "__main__":
    main()
