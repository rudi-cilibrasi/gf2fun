"""Verify three split-trace norm factorizations of the balanced sparse root.

Run with python-flint 0.9.0. The factors over F16 and F_(2^20) are read from
the receipt, and their coefficient norms, all field powers and all logarithms
are checked directly.
"""
import json
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, scalar
from check_1229_height_two_norm_pairs import require
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

TAPS = (163, 533, 1066)
RECEIPT = DATA / "degree-1229-balanced-dickson-descent.json"
CONSTANT_FIELDS = {4: 0x13, 20: 0x100009}


def dickson(n):
    """D_n(T) where D_n(z + z^-1) = z^n + z^-n in characteristic two."""
    x = polynomial(2)
    a, b = polynomial(0), x
    for digit in format(n, "b"):
        middle = a*b + x
        a, b = (middle, b*b) if digit == "1" else (a*a, middle)
    return a


def relative_norm(ring, code, width):
    coefficients = []
    while code:
        coefficients.append(scalar(code & ((1 << width)-1), ring.base_field()))
        code >>= width
    factor = ring(coefficients)
    require(factor.is_monic() and factor.is_irreducible(), "invalid relative place")
    product, conjugate = ring.one(), factor
    for _ in range(width):
        product *= conjugate
        conjugate = ring([c*c for c in conjugate])
    require(conjugate == factor and all(c.is_zero() or c.is_one() for c in product),
            "coefficient norm did not descend")
    return factor.degree(), polynomial(sum((not c.is_zero()) << j for j, c in enumerate(product)))


def verify():
    receipt = json.loads(RECEIPT.read_text())
    f = modulus(1229, TAPS)
    r = polynomial(2)
    require(irreducible(f) and gcd(163, GROUP) == 1, "incorrect sparse field")
    fields = {d: fq_default_poly_ctx(fq_default_ctx(
        modulus=binary_polynomial(mod, fmpz_mod_poly_ctx(2)), var="z"))
              for d, mod in CONSTANT_FIELDS.items()}
    r163 = r.pow_mod(163, f)
    bases = [r.pow_mod(GROUP // p, f) for p in PRIMES[:2]]
    require(all(not x.is_one() for x in bases), "invalid small-prime log bases")
    require(set(receipt) == {"1", "13", "41"}, "incorrect trace charts")
    for m in (1, 13, 41):
        n = 533 // m
        z = r.pow_mod(m, f)
        h = z + z.xgcd(f)[1]
        D = dickson(n)
        argument = D.compose_mod(h, f)
        t = r.pow_mod(533, f)
        require(argument == t + t.xgcd(f)[1] and (r163 + 1)*argument % f == 1,
                "incorrect sparse identity or Dickson argument")

        numerator, denominator = polynomial(1), polynomial(1)
        checksum = [0, 0]
        relative_degrees = []
        used = set()
        for row in receipt[str(m)]:
            mask, weight = int(row["mask"], 16), row["weight"]
            P = polynomial(mask)
            require(irreducible(P) and weight in (-2, -1, 1) and mask not in used,
                    "incorrect binary place or multiplicity")
            used.add(mask)
            if weight > 0:
                numerator *= P**weight
            else:
                denominator *= P**(-weight)
            if P.degree() > 1:
                width = row["width"]
                degree, norm = relative_norm(fields[width], int(row["relative_mask"], 16), width)
                require(norm == P**abs(weight), "incorrect relative norm or weight")
                relative_degrees.append(degree)
            else:
                require("relative_mask" not in row and "width" not in row, "unexpected scalar data")

            value = P.compose_mod(h, f)
            require(not value.is_zero() and not value.pow_mod(KNOWN, f).is_one() and
                    all(not value.pow_mod(GROUP // p, f).is_one() for p in PRIMES),
                    "missing a primary component or trivial cofactor projection")
            for i, (p, base, ell) in enumerate(zip(PRIMES[:2], bases, row["logs"], strict=True)):
                require(0 <= ell < p and base.pow_mod(ell, f) == value.pow_mod(GROUP // p, f),
                        "incorrect small-prime logarithm")
                checksum[i] += weight * ell
        expected = {1: [1]*4 + [3]*18, 13: [5]*4, 41: [3]*2}
        require(sorted(relative_degrees) == expected[m] and
                numerator == D+1 and denominator == D and
                numerator.compose_mod(h, f) == r163*denominator.compose_mod(h, f) % f and
                all((v-163) % p == 0 for v, p in zip(checksum, PRIMES[:2], strict=True)),
                "incorrect full signed factorization")
        print(f"m={m}, n={n}: verified {len(used)} binary values and {len(relative_degrees)} relative norms.")

    # For m=41 the two powers also give r itself by 4*41-163=1.
    z = r.pow_mod(41, f)
    z13 = z.pow_mod(13, f)
    require(r*(1+z13+z13*z13) % f == z.pow_mod(4, f)*(1+z13)**2 % f,
            "incorrect direct recovery of r")
    print("All three products give r^163. Every binary value passes all four prime-index tests.")


if __name__ == "__main__":
    verify()
