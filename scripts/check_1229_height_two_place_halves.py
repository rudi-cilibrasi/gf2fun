"""Replay the degree-44 and degree-430 descents in Seroussi's literal complement.

Build the adjacent C++17 source with -O3 -march=native -lntl and pass the
executable. Requires python-flint. The degree-430 replay takes about a minute.
"""

import argparse
import gzip
import json
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_factor_base import DATA


def require(claim, message):
    if not claim:
        raise ArithmeticError(message)


def unpack(packed, ring, scalars):
    return ring([scalars[(packed >> i) & 1023] for i in range(0, packed.bit_length(), 10)])


def absolute_parent(poly):
    product = poly
    twist = poly
    for _ in range(1, 10):
        twist = poly.context()([c*c for c in twist])
        product *= twist
    entries = [bits(c) for c in product]
    require(set(entries) == {0, 1} and len(entries) == 10*poly.degree()+1, "invalid absolute parent")
    return sum(b << j for j, b in enumerate(entries))


def verify_block(packed, residual, parent, ring, scalars, h):
    # Evaluate the homogeneous numerator h(Y)^m S(6/h(Y),Y).
    # S is the coefficient norm of the split source in (X,Y).
    m = parent.degree()//2
    width = m+1
    require(0 < packed.bit_length() <= 10*width*width, "invalid source polynomial")
    image = ring.zero()
    diagonal = ring.zero()
    for column in range(width):
        coefficients = [scalars[(packed >> (10*(row*width+column))) & 1023] for row in range(width)]
        column_polynomial = ring(coefficients)
        image += column_polynomial * (scalars[6]**column) * h**(m-column)
        diagonal += column_polynomial * ring.gen()**column
    require(residual.degree() == m and image.monic() == parent*residual,
            "second-level compact numerator differs from parent times residual")
    # Since m=11 is prime, testing for rational points rules out every
    # proper subfield. The bivariate source specializes to its diagonal on F_q.
    fixed_points = ring.gen()**1024 + ring.gen()
    require(m == 11 and (diagonal*residual).gcd(fixed_points).is_one(),
            "terminal point has smaller degree")


def check(backend, degrees):
    archive = json.loads((DATA/"degree-1229-height-two-seroussi-complement.json").read_text())
    require(archive["model"] == [6, 246] and archive["root"] == "seroussi" and
            archive["conjugate"] == 643 and archive["base_modulus"] == "0x409",
            "unexpected sparse-root model")
    with gzip.open(DATA/"degree-1229-height-two-models.json.gz", "rt") as stream:
        model, = [r for r in json.load(stream)["models"] if (r["u"], r["v"]) == (6, 246)]
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    field = unpack(int(model["relative_modulus_packed_hex"], 16), ring, scalars)
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % field
    require(sum((root.pow_mod(k, field) for k in (2, 6, 15, 1229)), ring.one()).is_zero(),
            "incorrect sparse root")
    pencils = json.loads((DATA/"degree-1229-height-two-sparse-pencils.json").read_text())
    quartic, = [row["p"] for row in pencils if
                (row["u"], row["v"], row["root"], row["j"]) == (6, 246, "seroussi", 643)]
    complement, remainder = divmod(root.pow_mod(1 << 643, field), ring([scalars[c] for c in quartic]))
    require(remainder.is_zero() and complement.degree() == 1224, "incorrect complementary polynomial")
    h = ring.gen()**2 + ring.gen() + scalars[246]
    q = 1024
    for d in degrees:
        parent_mask, = [int(s, 16) for deg, mult, s in archive["factors"] if deg == d and mult == 1]
        parent = unpack(parent_mask, ring, scalars)
        require(parent.degree() == d and parent.is_irreducible() and (complement % parent).is_zero(),
                "incorrect parent in the Seroussi complement")
        levels = 2 if d == 44 else 1
        output = subprocess.run([backend, str(levels), "128"],
                                input=f"{d} {absolute_parent(parent)} {parent_mask}\n", text=True,
                                capture_output=True, check=True)
        entries = iter(output.stdout.splitlines())
        first_index = 3 if d == 44 else 1
        require(next(entries) == f"line {d} {first_index} 1025 1", "incorrect first pencil")
        products = {1: ring.one(), -1: ring.one()}
        seen = set()
        terminal_count = largest_index = 0
        for i in range(1026):
            kind, sign, mask = next(entries).split()
            sign, mask = int(sign), int(mask)
            require(kind == "child" and sign == (1 if i < 1025 else -1) and mask not in seen,
                    "unexpected child or duplicate")
            seen.add(mask)
            child = unpack(mask, ring, scalars)
            require(child.degree() == d//2 and child.is_monic(), "wrong child degree")
            products[sign] = products[sign]*child % field
            if levels == 2:
                kind, degree, index, source_size, residual_size = next(entries).split()
                require((kind, degree, source_size, residual_size) == ("line", "22", "1025", "1")
                        and 1 <= int(index) <= 128, "invalid second pencil")
                largest_index = max(largest_index, int(index))
                kind, source, compact = next(entries).split()
                require(kind == "block", "missing second-level source")
                verify_block(int(source), unpack(int(compact), ring, scalars), child, ring, scalars, h)
                terminal_count += int(source_size)+int(residual_size)
        require(next(entries, None) is None, "extra children")
        left = (parent*products[-1] % field).pow_mod(q, field)
        right = h.pow_mod(q*(d//2), field)*products[1] % field
        unit = left*right.inverse_mod(field) % field
        require(unit.degree() == 0 and not unit.is_zero(), "original-field product identity failed")
        print(f"Degree {d}: 1,026 distinct degree-{d//2} child norms. "
              "Verified their signed product in the original field.", flush=True)
        if levels == 2:
            require(terminal_count == 1026**2 and largest_index == 16, "incorrect second-level census")
            print(f"All 1,026 second pencils verified, yielding {terminal_count:,} "
                  "degree-eleven terms before collecting repetitions.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--degree", type=int, choices=(44, 430))
    options = parser.parse_args()
    check(options.backend.resolve(), [options.degree] if options.degree else [44, 430])
