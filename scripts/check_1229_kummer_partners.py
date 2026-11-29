"""Verify the split Kummer witnesses through the octic in the certified q=1024 model.

Supply the offsets CSV exported by check_1229_bivariate_partners.py --combined
--export-laws. This replay reconstructs both sides from the field parameters.
"""

import argparse
import subprocess
import tempfile
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path

from check_1229_cubic_constant_descent import field_context
from check_1229_partner_differences import check_digest, read_offsets, write_controls
from check_1229_sparse_frobenius import support_table
from check_1229_subspace_partners import OCTIC, certificate_field
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


K = 1 << 20
FIELD, RING = field_context(20, 0x1C1989)
T = RING.gen()
H0, H1 = T**5 + T**2 + 1, T**3 + T
WITNESSES = (
    (123, 7, 1, 0x247af, 0x66613, 0xf2521, 3960),
    (123, 7, 1, 0x2f72b, 0xe0d32, 0x42a9, 3920),
    (123, 7, 1, 0x32f53, 0x886d4, 0x4b696, 3960),
    (123, 7, 1, 0x4e97d, 0xf6f17, 0x5c6ce, 3960),
    (123, 7, 1, 0x5144e, 0xb2bc1, 0x588cc, 3960),
    (123, 7, 1, 0x60aa1, 0xcbf1c, 0x6731a, 3920),
    (123, 7, 1, 0x7e9cc, 0xa0f87, 0x48d45, 3920),
    (123, 7, 1, 0xc7e7c, 0xd59cc, 0x85536, 3960),
    (123, 7, 1, 0xc97c6, 0x89c98, 0xd4d1f, 3960),
    (123, 7, 1, 0xca724, 0x9a62d, 0x6579f, 3920),
    (123, 7, 1, 0xcd567, 0x43123, 0xc6168, 3960),
    (123, 7, 1, 0xd3fca, 0xd8d2a, 0x8dc97, 3960),
    (123, 7, 1, 0xe2a73, 0x50ab0, 0x5d259, 3960),
    (123, 7, 1, 0xe55a1, 0xda268, 0x73e90, 3920),
    (123, 7, 1, 0xf9cd0, 0x7c349, 0x63693, 3960),
    (123, 7, 1, 0xfc635, 0x5d5bc, 0xf79e3, 3960),
    (451, 6, 7, 0xe92, 0xeb029, 0xba93c, 4880),
    (451, 6, 7, 0x5a925, 0x1876b, 0xc4dc4, 4880),
    (451, 6, 7, 0xca0d2, 0x1326b, 0xd866c, 4880),
    (451, 6, 7, 0xd77a1, 0xd1511, 0xd5fbb, 4880),
    (775, 8, 3, 0x1fa4f, 0x6bdfc, 0xa5d48, 2800),
    (775, 8, 3, 0x2d159, 0x5ab54, 0xdb99a, 2760),
    (775, 8, 3, 0xacae7, 0xb910, 0x9df4, 2800),
    (775, 8, 3, 0xfc16e, 0x265a3, 0x1162b, 2800),
    (1271, 8, 5, 0xf6066, 0x6629e, 0x5d49e, 3640),
)


def scalar(bits):
    if not 0 <= bits < K:
        raise ValueError("invalid coefficient")
    return FIELD([(bits >> i) & 1 for i in range(20)])


def binary_norm(factor):
    """Return the monic binary prime and its multiplicity in the coefficient norm."""
    initial = tuple(factor.coeffs())
    if not initial or initial[-1] != 1:
        raise ArithmeticError("expected a monic irreducible")
    conjugate = initial
    product = RING.one()
    for length in range(1, 21):
        product *= RING(list(conjugate))
        conjugate = tuple(c.frobenius(1) for c in conjugate)
        if conjugate == initial:
            break
    if conjugate != initial or 20 % length or any(c not in (0, 1) for c in product.coeffs()):
        raise ArithmeticError("invalid binary coefficient norm")
    mask = sum((c == 1) << i for i, c in enumerate(product.coeffs()))
    return mask, 20 // length


@cache
def linear_norm(root):
    return binary_norm(T + root)


def source_factors(n, p, r, gamma):
    # The n distinct values gamma*zeta^i give all n-th roots of gamma^n.
    if (K-1) % n or p == r or not gamma:
        raise ArithmeticError("invalid split source")
    zeta = FIELD.gen()**((K-1)//n)
    current = gamma
    roots = set()
    factors = Counter()
    for _ in range(n):
        if current in roots:
            raise ArithmeticError("the proposed generator has insufficient order")
        roots.add(current)
        if current != 1:
            root = (p + current*r)/(1+current)
            mask, e = linear_norm(root)
            factors[mask] += e
        current *= zeta
    if current != gamma:
        raise ArithmeticError("incorrect Kummer orbit")
    return factors


def check_witness(row, field, base, logs, slope=5):
    n, j, a, p_bits, r_bits, gamma_bits, degree = row
    p, r, gamma = map(scalar, (p_bits, r_bits, gamma_bits))
    q = 1 << j
    if q > 1024:
        raise ValueError("unsupported source exponent")
    b, z = n - a*q, 1024//q
    left = source_factors(n, p, r, gamma)
    u, v = (T+p**1024)**a, (T+r**1024)**a
    low_p, low_r = (H0 + p*H1)**(abs(b)*z), (H0 + r*H1)**(abs(b)*z)
    if b < 0:
        low_p, low_r = low_r, low_p
    compact = u*low_p + gamma**(n*z)*v*low_r
    right = Counter()
    for factor, multiplicity in compact.factor()[1]:
        mask, e = binary_norm(factor)
        right[mask] += e*multiplicity
    if sum((m.bit_length()-1)*e for m, e in right.items()) != 20*compact.degree():
        raise ArithmeticError("the compact factorization has incorrect total degree")
    missing = set(right) - logs.keys()
    if OCTIC not in missing or len(missing) != 2:
        raise ArithmeticError("expected the octic and one uncatalogued factor")
    partner, = missing - {OCTIC}
    if partner.bit_length()-1 != degree:
        raise ArithmeticError("incorrect partner degree")

    rhs = z*sum(e*logs[m] for m, e in left.items())
    rhs += 1024*20*abs(b)*z*(logs[2] + 2*logs[3])
    if b < 0:
        for point in (p, r):
            mask, e = linear_norm(point)
            rhs += abs(b)*z*e*logs[mask]
    rhs -= 1024*sum(e*logs[m] for m, e in right.items() if m not in missing)
    u, v = 1024*right[OCTIC], 1024*right[partner]
    if u != 5120 or u != slope*v or gcd(v, GROUP) != 1:
        raise ArithmeticError("unexpected slope or nonunit exponent")
    combination = (polynomial(OCTIC).pow_mod(slope, field)*polynomial(partner)) % field
    exponent = rhs*pow(v, -1, COFACTOR) % COFACTOR
    if combination.pow_mod(KNOWN, field) != base.pow_mod(exponent, field):
        raise ArithmeticError("projected Kummer exponent failed")
    if gcd(exponent, COFACTOR) != 1 or any(
        element.pow_mod(GROUP//prime, field) == 1
        for prime in PRIMES for element in (polynomial(partner), combination)
    ):
        raise ArithmeticError("a known-prime or projected full-order test failed")
    return partner, exponent*pow(slope, -1, COFACTOR) % COFACTOR


def compare_sparse(backend, cache_path, field, additions):
    check_digest(cache_path)
    supports = support_table().T
    with tempfile.TemporaryFile(mode="w+") as stream:
        print(KNOWN, len(supports), file=stream)
        for a, b, c in supports:
            print(a, b, c, file=stream)
        print(mask_of(field), COFACTOR, len(additions), file=stream)
        for partner, offset in additions.items():
            print(partner, 5*offset % COFACTOR, file=stream)
        print(*PRIMES, file=stream)
        write_controls(stream, field)
        print(1, "0 63", 1229, sep="\n", file=stream)
        stream.seek(0)
        result = subprocess.run([backend.resolve(), "compare", cache_path.resolve()],
                                stdin=stream, capture_output=True, text=True, check=True)
    print(result.stdout, end="")
    lines = [line for line in result.stdout.splitlines() if "exact orbit matches." in line]
    if (len(lines) != 3 or any(not line.endswith(", 0 exact orbit matches.") for line in lines)
            or "Recovered all 19 projected pencil controls." not in result.stdout.splitlines()):
        raise ArithmeticError("a sparse comparison found a match or missed a control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offsets", type=Path)
    parser.add_argument("--sparse-backend", type=Path,
                        help="compiled check_1229_partner_differences.cpp")
    parser.add_argument("--cache", type=Path, help="complete sparse trace cache")
    args = parser.parse_args()
    if bool(args.sparse_backend) != bool(args.cache):
        parser.error("supply both --sparse-backend and --cache")
    previous = dict(read_offsets(args.offsets))
    field, _, base, logs = certificate_field()
    control = (451, 6, 7, 0xd4852, 0x3e1e6, 0x51a75, 976)
    old_partner, old_offset = check_witness(control, field, base, logs, slope=1)
    if previous.get(old_partner) != old_offset:
        raise ArithmeticError("failed to recover the certified degree-976 partner")
    offsets = dict(previous)
    for row in WITNESSES:
        partner, offset = check_witness(row, field, base, logs)
        if partner in offsets:
            raise ArithmeticError("duplicate partner")
        offsets[partner] = offset
    if len({mask_of(polynomial(p) % field) for p in offsets}) != len(offsets):
        raise ArithmeticError("two masks represent the same element")
    powers = [pow(offset, 1229, COFACTOR) for offset in offsets.values()]
    if any(gcd(a-b, COFACTOR) != 1 for a, b in combinations(powers, 2)):
        raise ArithmeticError("two failure residues share a binary Frobenius orbit")
    additions = offsets.keys() - previous.keys()
    for prime in PRIMES:
        projections = {mask_of(polynomial(p).pow_mod(GROUP//prime, field)) for p in additions}
        if len(projections) != len(additions):
            raise ArithmeticError("a ratio between new partners fails a known-prime test")
    print(f"{len(WITNESSES)} new primitive Kummer combinations; "
          f"{len(offsets)} values with pairwise coprime indices; "
          f"at least {len(offsets)-13} primitive.")
    if args.sparse_backend:
        compare_sparse(args.sparse_backend, args.cache, field,
                       {p: offsets[p] for p in sorted(additions)})


if __name__ == "__main__":
    main()
