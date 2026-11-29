"""Count the weights of every polynomial in the 411,716-element octic orbit family.

Build the companion C++ source with -O3 -march=native -fopenmp -lntl.
Pass the executable path and a CSV from the verified --combined --export-laws option.
Add --known-centers for the eight primitive families or --example alone for the explicit witness.
"""

import argparse
import csv
import json
import subprocess
import sys
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_partner_differences import read_offsets
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N
from check_factor_base import DATA, polynomial


def verify_example():
    record = json.loads((DATA / "degree-1229-explicit-primitive.json").read_text())
    name = "degree-1229-q1024-certificate.json"
    certificate = json.loads((DATA / name).read_text())
    if record["field_certificate"] != name or certificate["degree"] != N:
        raise ArithmeticError("the witness names a different field")
    field = polynomial(int(certificate["modulus_hex"], 16))
    exponent = int(record["generator_exponent_hex"], 16)
    mask = int(record["minimal_polynomial_hex"], 16)
    if not 0 < exponent < GROUP or gcd(exponent, GROUP) != 1:
        raise ArithmeticError("the exponent does not preserve full order")
    root = polynomial(2).pow_mod(exponent, field)
    f = polynomial(mask)
    if f.degree() != N or mask.bit_count() != record["weight"] or f.compose_mod(root, field) != 0:
        raise ArithmeticError("the recorded polynomial does not certify the claimed weight and root")
    print(f"Verified a {mask.bit_count()}-term degree-{N} primitive polynomial.")


def verify_known_centers(offsets):
    """Certify that all eight translated sets are disjoint and have unit exponents."""
    powers = [pow(b, N, COFACTOR) for b in offsets if b]
    for center in range(8):
        center_power = pow(center, N, COFACTOR)
        product = 1
        for value in powers:
            product = product*(value-center_power) % COFACTOR
        if gcd(product, COFACTOR) != 1:
            raise ArithmeticError("a translated exponent is a nonunit")
    orbit = set()
    for value in offsets:
        if value:
            for _ in range(N):
                orbit.add(value)
                value = 2*value % COFACTOR
    if len(orbit) != 335*N:
        raise ArithmeticError("coincident orbit residues")
    for gap in range(1, 8):
        if any((value+gap) % COFACTOR in orbit for value in orbit):
            raise ArithmeticError("the translates overlap")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", nargs="?", type=Path)
    parser.add_argument("laws", nargs="?", type=Path)
    parser.add_argument("--example", action="store_true", help="verify the explicit primitive polynomial")
    parser.add_argument("--known-centers", action="store_true", help="count the eight translated primitive families")
    args = parser.parse_args()
    if args.example:
        verify_example()
        return
    if args.backend is None or args.laws is None:
        parser.error("the orbit census requires the backend and the verified offset CSV")
    pairs = read_offsets(args.laws)
    field, _ = read_table()
    lines = [f"{field} {KNOWN} {COFACTOR} {len(pairs)}", *(str(b) for _, b in pairs)]
    roots = json.loads((DATA / "degree-1229-pencil-roots.json").read_text())["roots"]
    lines.append(str(len(roots)))
    for row in roots:
        mask = 1 + sum(1 << i for i in (row["tap"], 263, 483, N))
        lines.append(f"{int(row['root_hex'], 16)} {mask}")
    command = [args.backend.resolve()]
    table_name = "degree-1229-partner-orbit-weights.csv"
    total = 411716
    if args.known_centers:
        verify_known_centers([b for _, b in pairs])
        command.append("--known-centers")
        table_name = "degree-1229-known-orbit-weights.csv"
        total = 3293720
    result = subprocess.run(command, input="\n".join(lines)+"\n", text=True,
                            stdout=subprocess.PIPE, check=True)
    histogram = [tuple(map(int, row.split())) for row in result.stdout.splitlines()]
    with (DATA / table_name).open() as stream:
        table = [(int(row["weight"]), int(row["count"])) for row in csv.DictReader(stream)]
    if histogram != table or sum(c for _, c in histogram) != total:
        raise ArithmeticError("the computed weight census disagrees with the archive")
    sys.stdout.write(result.stdout)


if __name__ == "__main__":
    main()
