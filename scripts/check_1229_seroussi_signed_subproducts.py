"""Check all ternary subproducts of the twenty literal Seroussi scalar factors.

Build the adjacent C++17 file with -O3 -march=native -lntl -lgmp, with the
libraries after the source. Run this script with --backend /path/to/executable.
Uses the same CPython 3.11, python-flint 0.9.0, NumPy and SymPy environment as
check_1229_seroussi_additive_fibres.py and its published scalar-log archive.
"""
import argparse
import subprocess
from pathlib import Path

from check_1229_height_two_norm_pairs import load_json, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_additive_fibres import reduction, source
from check_degree_1229 import KNOWN
from check_factor_base import DATA


def check(backend):
    ids, _, quartics = source()
    require(ids == [259, 694, 3048, 3952, 4018, 4219, 4544, 4619, 5441, 7428,
                    8527, 8984, 9601, 12660, 15984, 17929, 17987, 19655, 19692, 20385],
            "different literal scalar source")
    logs = cofactor_exponents(DATA/"degree-1229-height-two-cofactor.h2log")
    total, _ = reduction(quartics, logs)
    model, = [row for row in load_json("degree-1229-frobenius-models.json") if row["q"] == 1024]
    anchor, = [row for row in load_json("degree-1229-height-two-gauss-bridge.json")["elements"]
               if row["name"] == "W0"]
    inputs = [int(model["modulus_hex"], 16), int(model["sparse_root_hex"]["seroussi"], 16),
              int(anchor["power_basis_hex"], 16), KNOWN, total, *(logs[i] for i in ids)]
    result = subprocess.run([backend.resolve()], input=" ".join(map(str, inputs)), text=True,
                            check=True, capture_output=True)
    require(result.stdout == "18 projected targets, 3486784401 signed tuples each, zero matches; one exact control.\n",
            "unexpected signed-subproduct result")
    print(result.stdout, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True)
    check(parser.parse_args().backend)
