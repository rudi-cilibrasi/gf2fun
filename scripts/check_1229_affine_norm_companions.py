"""Verify affine norms of four sparse roots. Add --census for the 65,536 power window."""

import argparse
import json
import re
from math import comb, gcd, prod

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx

from check_1229_frobenius_height import read_supports
from check_1229_linear_fraction_norms import circle_index, constant_index, support_mask
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import X, mask_polynomial, require

# Constant degree, sparse taps, exponent in the binary field.
ROWS = ((275, (14, 24, 275), 5045), (283, (14, 40, 283), 5013),
        (285, (2, 43, 279), 5029), (302, (27, 32, 302), 4937))
FACTORS = {
    275: (23, 31, 89, 601, 881, 1801, 3191, 201961, 382027665134363932751,
          4074891477354886815033308087379995347151),
    283: (9623, 68492481833, 23579543011798993222850893929565870383844167873851502677311057483194673),
    285: (7, 31, 151, 191, 32377, 524287, 1212847, 420778751, 30327152671,
          1491477035689218775711, 25349242986637720573561),
    302: (3, 18121, 55871, 165799, 2332951, 18717738334417, 7289088383388253664437433,
          50834050824100779677306460621499),
}


def quadratic_projection(f, p, exponent):
    small = fq_default_ctx(modulus=X**2 + X + 1, var="w")
    ring = fq_default_poly_ctx(small)
    parts = ring([small(int(c)) for c in p]).factor()[1]
    require(len(parts) == 2 and all(l.degree() == 151 and e == 1 for l, e in parts),
            "unexpected splitting over the quaternary field")
    base = fq_default_ctx(modulus=f, var="r")
    coefficients = [v.to_list() for v in parts[0][0]]
    a, b = (base([int(v[j]) for v in coefficients]) for j in range(2))
    norm = a.square() + a*b + b.square()
    require(norm == base.gen()**exponent, "incorrect quadratic norm")
    primes = json.loads((DATA / "degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(prod(primes) == GROUP+2 and all(fmpz(p).is_prime() for p in primes),
            "incomplete circle factorization")
    require(circle_index((b.square()/norm, base.zero()), primes) == 1,
            "quadratic element misses a relative prime")


def projective_count(h):
    # Choose disjoint numerator and denominator supports, then their multiplicities.
    compositions = [comb(h-1, i-1) for i in range(1, h+1)]
    return sum(comb(N, i)*comb(N-i, j)*a*b
               for i, a in enumerate(compositions, 1)
               for j, b in enumerate(compositions, 1))


def check_companions():
    for degree, taps, exponent in ROWS:
        a, b, c = taps
        f = mask_polynomial(support_mask(taps))
        gap = N - 4*c
        p = X.pow_mod(exponent, f)
        require(exponent == 4*N+gap and p == 1+X**a+X**b+X**c + X**gap*(1+X**(4*a)+X**(4*b)),
                "incorrect cancellation of fourth powers")
        require(f.is_irreducible() and p.degree() == degree and p.is_irreducible(),
                "incorrect degrees or reducible companion")
        primes = FACTORS[degree]
        require(prod(primes) == (1 << degree)-1 and all(fmpz(z).is_prime() for z in primes),
                "incomplete constant group factorization")
        require(constant_index(X, p, primes) == constant_index(f % p, p, primes) == 1,
                "constant-field order test failed")
        require(gcd(exponent*degree, GROUP) == 1 and all(X.pow_mod(GROUP//z, f) != 1 for z in PRIMES)
                and X.pow_mod(KNOWN, f) != 1, "base group test failed")
        constant_order = (1 << degree)-1
        require(gcd(N, constant_order) == 1, "incompatible coefficient group")
        floor = KNOWN * 306915609028624514345
        bound = floor * constant_order * projective_count((degree-1)//2)
        if degree == 302:
            quadratic_projection(f, p, exponent)
            require(gcd(constant_order, (GROUP+1)**2-1) == 3, "wrong subfield intersection")
            bound = floor * (GROUP+2) * (constant_order//3) * projective_count(75)
        require(bound.bit_length()-1 == {275: 1883, 283: 1917, 285: 1925, 302: 2696}[degree],
                "incorrect multiplicative order bound")
    print("Verified all four pairs of primitive constant-field elements and the full quadratic projection.")


LIMIT = 65536
BOUND = 310
PRECISION = LIMIT+1
SERIES_MASK = (1 << PRECISION)-1
# A zero run of N-BOUND-1 bits contains at least this many whole zero bytes.
ZERO_BYTES = re.compile(b"\x00{%d,}" % ((N-BOUND-1-7)//8))


def sparse_remainders(taps):
    """Recover odd-weight residues with constant term one and degree in [2, BOUND]."""
    gaps = tuple(N-e for e in (*reversed(taps), 0))
    # In characteristic two, 1/F is the product of F^(2^j) to this precision.
    inverse = 1
    scale = 1
    while scale*gaps[0] < PRECISION:
        before = inverse
        for gap in gaps:
            if gap*scale >= PRECISION:
                break
            inverse ^= before << (gap*scale)
        inverse &= SERIES_MASK
        scale *= 2

    a, b, c = taps
    for run in ZERO_BYTES.finditer(inverse.to_bytes((PRECISION+7)//8, "little")):
        bit = (inverse & ((1 << (8*run.start()))-1)).bit_length()-1
        if bit < 0 or N+bit > LIMIT:
            continue
        # The reciprocal of this prefix is the quotient of X^(N+bit) by f.
        # Only its lowest N coefficients can contribute to the remainder.
        width = min(N, bit+1)
        tail = (inverse >> (bit+1-width)) & ((1 << width)-1)
        quotient = int(format(tail, f"0{width}b")[::-1], 2)
        value = (quotient ^ (quotient << a) ^ (quotient << b) ^ (quotient << c)) & ((1 << N)-1)
        if 1 < value.bit_length()-1 <= BOUND and value.bit_count() % 2:
            yield N+bit, value


def census():
    hits = []
    for forward in read_supports():
        for taps in (forward, tuple(N-j for j in reversed(forward))):
            for exponent, value in sparse_remainders(taps):
                p = mask_polynomial(value)
                if p.is_irreducible():
                    f = mask_polynomial(support_mask(taps))
                    require(X.pow_mod(exponent, f) == p, "incorrect recovered modular power")
                    hits.append((p.degree(), taps, exponent))
    require(sorted(hits) == list(ROWS), f"unexpected power window: {sorted(hits)}")
    print("Checked all 639,166 oriented supports through exponent 65,536.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    check_companions()
    if args.census:
        census()
