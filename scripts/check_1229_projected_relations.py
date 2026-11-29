"""Test whether a sparse power and a known reference differ by an element of order dividing K.

Example build: c++ -O3 -march=native -fopenmp scripts/check_1229_projected_relations.cpp -lntl -o /tmp/projected
Example run: uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/check_1229_projected_relations.py /tmp/projected
"""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_power_transfers import write_input
from check_degree_1229 import COFACTOR, KNOWN
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import mask_of


def controls(stream):
    model, _ = read_table()
    field = polynomial(model)
    x = polynomial(2)
    twist = x.pow_mod(COFACTOR, field)
    if twist == 1 or twist.pow_mod(KNOWN, field) != 1:
        raise ArithmeticError("the control twist needs nontrivial order dividing K")
    expected = []
    for i, row in enumerate(json.loads((DATA / "degree-1229-pencil-roots.json").read_text())["roots"]):
        taps = (263, 483, row["tap"])
        root = polynomial(int(row["root_hex"], 16))
        if modulus(1229, taps).compose_mod(root, field) != 0:
            raise ArithmeticError("invalid control root")
        power = 2*(i % 4) + 1
        reference = root.pow_mod(power, field) * twist % field
        expected.append((*taps, power, mask_of(reference)))
    print(model, len(expected), file=stream)
    for *_, mask in expected:
        print(mask, file=stream)
    print(len(expected), file=stream)
    for a, b, c, _, _ in expected:
        print(a, b, c, file=stream)
    return sorted(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--self-test", action="store_true", help="recover 19 known matches after a nontrivial twist")
    parser.add_argument("--max-power", type=int, default=7)
    args = parser.parse_args()
    if not 1 <= args.max_power <= 1023:
        parser.error("--max-power must be between 1 and 1023")
    with tempfile.TemporaryFile("w+") as stream:
        print(KNOWN, file=stream)
        if args.self_test:
            expected = controls(stream)
            limit = 7
        else:
            write_input(stream)
            limit = args.max_power
        stream.seek(0)
        proc = subprocess.run([args.backend.resolve(), str(limit)], stdin=stream, text=True,
                              capture_output=True, check=True)
    matches = sorted(tuple(map(int, line.split())) for line in proc.stdout.splitlines())
    if args.self_test and matches != expected:
        raise ArithmeticError("failed to recover the 19 prescribed projected matches")
    for row in matches:
        print(*row)
    print(proc.stderr.strip())


if __name__ == "__main__":
    main()
