"""Verify logarithmic identities for norms in the q=512 quartic model.

The supplementary archive gives the four known prime components for each
orbit in the existing projected table. The combined logarithms are keyed by
monic polynomials over F4. The optional NTL backend is compiled from
census_1229_factor_base.cpp.
"""
import argparse
import gzip
import json
import struct
from collections import Counter
from math import gcd
from pathlib import Path

from flint import fq_default_ctx, fq_default_poly_ctx

from check_1229_complete_factor_base_logs import native_powers
from check_1229_factor_base_pairs import check_pair_counting, cofactor_products, pair_indices
from check_1229_q256_quintic_models import model_field
from check_1229_quaternary_fibre_logs import Constants, RECEIPT, catalogue, degree as polynomial_degree
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


MODEL = (669, 20)
COUNTS = {9: 29144, 10: 104968}
WIDTH = (KNOWN.bit_length() + 7) // 8


def supplements(extension):
    path = DATA / f"degree-1229-quartic-norm-components-{extension}.bin.gz"
    with gzip.open(path, "rb") as stream:
        header = stream.read(12)
        if len(header) != 12:
            raise ValueError("truncated norm-log header")
        magic, degree, count = struct.unpack("<4sII", header)
        if magic != b"G4K1" or degree != extension or count != COUNTS[extension]:
            raise ValueError("incorrect constant field or number of entries")
        rows = {}
        previous = -1
        for _ in range(count):
            record = stream.read(4+WIDTH)
            key = int.from_bytes(record[:4], "little")
            exponent = int.from_bytes(record[4:], "little")
            if len(record) != 4+WIDTH or key <= previous or exponent >= KNOWN:
                raise ValueError("invalid orbit representative or exponent")
            rows[key] = exponent
            previous = key
        if stream.read(1) or rows.get(0) != 1:
            raise ValueError("incorrect normalization or extra data")
    return rows


def read_norm_logs(extension=9):
    initial = {}
    Constants(extension).load(initial, supplements(extension))
    if len(initial) != COUNTS[extension] or initial.get(4) != 1:
        raise ArithmeticError("incorrect factor base or generator")
    return initial


def power_basis(generator, ambient):
    """Invert the binary power basis of an element of the degree-N subfield."""
    pivots = {}
    power = polynomial(1)
    for j in range(N):
        column, expression = mask_of(power), 1 << j
        while column and column.bit_length() in pivots:
            row, value = pivots[column.bit_length()]
            column ^= row
            expression ^= value
        if not column:
            raise ArithmeticError("the norm anchor does not have the required binary degree")
        pivots[column.bit_length()] = (column, expression)
        power = power * generator % ambient

    # Apply up to eight elementary eliminations at a time to each new value.
    blocks = []
    for shift in range(0, ambient.degree(), 8):
        indices = [i for i in range(shift+8, shift, -1) if i in pivots]
        if not indices:
            continue
        bitmask = sum(1 << (i-shift-1) for i in indices)
        operations = {}
        for key in range(256):
            if key & ~bitmask:
                continue
            row = value = 0
            for idx in indices:
                if ((key << shift) ^ row) & (1 << (idx-1)):
                    u, v = pivots[idx]
                    row ^= u
                    value ^= v
            operations[key] = (row, value)
        blocks.append((shift, bitmask, operations))

    def convert(column):
        value = 0
        for shift, bitmask, table in reversed(blocks):
            row, add = table[(column >> shift) & bitmask]
            column ^= row
            value ^= add
        if column:
            raise ArithmeticError("field norm outside the binary subfield")
        return value

    modulus = (1 << N) | convert(mask_of(power))
    if not irreducible(polynomial(modulus)) or polynomial(modulus).compose_mod(generator, ambient) != 0:
        raise ArithmeticError("incorrect minimal polynomial of the norm anchor")
    return convert, modulus


def field_values(keys, extension=None):
    ambient, omega = model_field(*MODEL, q=512)
    models = json.loads((DATA / "degree-1229-quaternary-models.json").read_text())
    model = next(row for row in models if row["id"] == 21149)
    if (mask_of(ambient) != int(model["binary_modulus_hex"], 16) or
            mask_of(omega) != int(model["constant_generator_hex"], 16)):
        raise ArithmeticError("field coordinates disagree with the certified primitive anchor")
    x = polynomial(2)
    xbar = x.pow_mod(1 << N, ambient)
    anchor = x*xbar % ambient
    if (anchor.pow_mod(GROUP, ambient) != 1 or
            any(anchor.pow_mod(GROUP//p, ambient) == 1 for p in PRIMES)):
        raise ArithmeticError("the anchor failed a known prime-index test")
    convert, modulus = power_basis(anchor, ambient)
    constants = fq_default_ctx(2, 2, "w")
    ring = fq_default_poly_ctx(constants)
    c = [constants([i & 1, i >> 1]) for i in range(4)]
    powers, conjugates = [polynomial(1)], [polynomial(1)]
    maximum_degree = extension if extension is not None else max(map(polynomial_degree, keys))
    for _ in range(maximum_degree):
        powers.append(powers[-1]*x % ambient)
        conjugates.append(conjugates[-1]*xbar % ambient)

    def evaluate(coeffs, terms, w):
        a, b = polynomial(0), polynomial(0)
        for j, digit in enumerate(coeffs):
            if digit & 1:
                a += terms[j]
            if digit & 2:
                b += terms[j]
        return (a+b*w) % ambient

    images = []
    for key in keys:
        coefficients = [(key >> i) & 3 for i in range(0, key.bit_length(), 2)]
        degree = len(coefficients)-1
        if (degree < 1 or (extension is not None and extension % degree) or coefficients[-1] != 1
                or not ring([c[digit] for digit in coefficients]).is_irreducible()):
            raise ArithmeticError("invalid monic irreducible in the constant-field norm table")
        left = evaluate(coefficients, powers, omega)
        right = evaluate(coefficients, conjugates, omega+1)
        images.append(convert(mask_of(left*right % ambient)))
    return modulus, images


def check_translates(exponents, expected):
    loads = [Counter(e % p for e in exponents) for p in PRIMES]
    peaks = [max(counts.values()) for counts in loads]
    occupied = [len(counts) for counts in loads]
    if peaks != expected["peaks"] or occupied != expected["occupied"]:
        raise ArithmeticError("incorrect prime class loads for the joint norm table")
    disjoint = expected["disjoint"]
    if (any(loads[j][v] != peaks[j] for j, v in enumerate(disjoint))
            or any(all(e % PRIMES[j] == v for j, v in enumerate(disjoint)) for e in exponents)):
        raise ArithmeticError("claimed largest classes overlap or have smaller size")
    for t in range(expected["first_all"] + 1):
        if any(counts[-t % p] for p, counts in zip(PRIMES, loads, strict=True)):
            continue
        if all(gcd(e + t, GROUP) == 1 for e in exponents):
            if t != expected["first_all"]:
                raise ArithmeticError("earlier simultaneous primitive translate")
            print(f"All {len(exponents)} norms are primitive at shift {t}. "
                  f"The minimum for any shift is {len(exponents) - sum(peaks)} minus omega(C).")
            return
    raise ArithmeticError("no simultaneous success at the reported shift")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--extension", choices=COUNTS, type=int, help="single constant extension (default 9)")
    source.add_argument("--fibres", type=Path, help="rebuild both extensions and all derived norms with the fibre backend")
    parser.add_argument("--backend", type=Path, help="NTL binary for direct field powering")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--pair-orders", action="store_true",
                        help="also check all product and quotient orders in the joint catalogue")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.pair_orders and not args.fibres:
        parser.error("--pair-orders requires the combined catalogue from --fibres")
    if args.fibres:
        logs, _ = catalogue(json.loads(RECEIPT.read_text()), args.fibres.resolve(), args.jobs, supplements)
        if len(logs) != 245974:
            raise ArithmeticError("incomplete joint fibre catalogue")
        extension = None
    else:
        extension = args.extension or 9
        logs = read_norm_logs(extension)
    modulus, images = field_values(logs, extension)
    if images[list(logs).index(4)] != 2:
        raise ArithmeticError("wrong anchor coordinate")
    if args.backend:
        native_powers(args.backend, modulus, zip(images, logs.values(), strict=True), args.jobs)
    else:
        x, field = polynomial(2), polynomial(modulus)
        for image, exponent in zip(images, logs.values(), strict=True):
            if polynomial(image) != x.pow_mod(exponent, field):
                raise ArithmeticError("incorrect field power for a displayed norm")
    if len(set(images)) != len(images):
        raise ArithmeticError("different polynomial keys gave equal norm values")
    indices = Counter(gcd(e, GROUP) for e in logs.values())
    print("Multiplicative indices and counts", dict(sorted(indices.items())))
    units = indices[1]
    print(f"Verified {len(logs)} norm values at the specified anchor. "
          f"{units} recorded exponents are units modulo the group order.")


    if args.pair_orders:
        evidence = json.loads((DATA / "degree-1229-quaternary-pair-orders.json").read_text())
        exponents = list(logs.values())
        check_pair_counting()
        if cofactor_products(exponents) != evidence["cofactor_residues"]:
            raise ArithmeticError("incorrect joint sum or difference product")
        for kind, counts in zip(("product", "quotient"), pair_indices(exponents), strict=True):
            expected = {int(i): c for i, c in evidence["indices"][kind].items()}
            if counts != expected:
                raise ArithmeticError(f"incorrect {kind} order histogram")
            print(f"{kind} indices {counts}")
        check_translates(exponents, evidence["translates"])


if __name__ == "__main__":
    main()
