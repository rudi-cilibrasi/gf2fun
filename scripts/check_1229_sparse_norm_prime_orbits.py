"""Compare the signed Frobenius orbits of all sparse roots and both norm banks.

Build decode_1229_sparse_norm_orbits.cpp and check_1229_height_two_signed_components.cpp
with NTL and C++17, using OpenMP for the latter. Pass the paths of both binaries,
the common normal coordinates from check_1229_common_roots.py, and the linear
and irreducible cubic coordinate banks from check_1229_height_two_cubic_census.py.
"""

import argparse
import csv
import gzip
import hashlib
import io
from math import comb
import os
import shutil
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_1229_height_two_norm_pairs import load_json, valid
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


SPARSE = 319583
LINEAR = 524800
CUBIC = 349867
RECEIPT = "degree-1229-sparse-norm-prime-orbits.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sample_controls(bank, modulus, supports):
    def key(x, field_mask, p):
        field = polynomial(field_mask)
        z = x.pow_mod(GROUP // p, field)
        inverse = z.xgcd(field)[1] % field
        return minimal_polynomial(mask_of(z + inverse), field_mask)

    with bank.open("rb") as source:
        for i in (0, SPARSE//2, SPARSE-1):
            taps = map(int, supports[i+1].split())
            native = (1 << N) + 1 + sum(1 << k for k in taps)
            source.seek(160*i)
            x = polynomial(int.from_bytes(source.read(160), "little"))
            for p in PRIMES[2:]:
                a = key(x, modulus, p)
                require(a.bit_length() == N+1 and a == key(polynomial(2), native, p),
                        "native sparse field and common generator field gave different orbit labels")


def verify_report(report):
    expected = set()
    receipt = load_json(RECEIPT)["large_prime_orbits"]
    totals = dict(sparse_classes=SPARSE, norm_classes=LINEAR+CUBIC-1, common_classes=0,
                  joint_classes=SPARSE+LINEAR+CUBIC-1, max_multiplicity=2, overlaps=[[0, 1142]])
    require(receipt == {str(p): totals for p in PRIMES[2:]}, "incorrect recorded orbit counts")
    for p in PRIMES[2:]:
        expected.add(f"orbit {p} 0 1142")
        expected.add(f"prime {p} classes {LINEAR+CUBIC+SPARSE-1} max 2")
    lines = report.splitlines()
    require(len(lines) == len(expected) and set(lines) == expected,
            f"unexpected joint orbit census:\n{report}")
    for p in PRIMES[2:]:
        print(f"At {p}: {SPARSE} distinct sparse orbits, {LINEAR+CUBIC-1} distinct norm orbits, "
              "zero common orbits. Norm input rows 0 and 1142 share an orbit.")
    elements = 2*1229*SPARSE
    print(f"The {elements} sparse roots have {comb(elements, 2)} unordered pairs with distinct "
          f"projections. All {(LINEAR+CUBIC)*elements} sparse-root and norm choices differ at both primes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("decoder", "census", "common_normal", "linear_coordinates", "cubic_coordinates"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--export-sparse", type=Path, help="save the verified packed sparse coordinates")
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    normal = load_json("degree-1229-common-root-coordinates.json")
    norms = load_json("degree-1229-height-two-cubic-census.json")
    receipt = load_json(RECEIPT)
    inputs_meta = receipt["inputs"]
    require([inputs_meta[k] for k in ("sparse_reciprocal_pairs", "linear_norms", "cubic_norms")]
            == [SPARSE, LINEAR, CUBIC] and receipt["positive_control"] ==
            {"norm_rows": [0, 1142], "second_exponent": 2048}, "incorrect inputs or positive control")
    model, = [r for r in load_json("degree-1229-frobenius-models.json") if r["q"] == 1024]
    require(normal["count"] == 2*SPARSE and valid(args.common_normal, 2*SPARSE*160, normal["sha256"])
            and valid(args.linear_coordinates, LINEAR*160, norms["coordinates_sha256"])
            and valid(args.cubic_coordinates, CUBIC*160, norms["cubic_coordinates_sha256"]),
            "input coordinate bank failed its published checksum")
    contents = gzip.decompress(SUPPORTS.read_bytes())
    require(hashlib.sha256(contents).hexdigest() == SUPPORT_DIGEST, "incorrect sparse supports")
    modulus, period = (int(model[k], 16) for k in ("modulus_hex", "period_hex"))
    with args.linear_coordinates.open("rb") as source:
        first = polynomial(int.from_bytes(source.read(160), "little"))
        source.seek(1142*160)
        second = polynomial(int.from_bytes(source.read(160), "little"))
    field = polynomial(modulus)
    require(first * second.pow_mod(2048, field) % field == 1,
            "the two control labels are not inverse Frobenius conjugates")
    inputs = [f"{modulus} {period}"]
    for row in csv.DictReader(io.StringIO(contents.decode("ascii"))):
        inputs.append(" ".join(row[k] for k in ("a", "b", "c")))
    require(len(inputs) == SPARSE+1, "incomplete sparse support list")
    with TemporaryDirectory() as tmp:
        sparse = Path(tmp) / "sparse.bin"
        subprocess.run([args.decoder.resolve(), args.common_normal, sparse],
                       input="\n".join(inputs)+"\n", text=True, check=True)
        require(valid(sparse, SPARSE*160, inputs_meta["sparse_generator_coordinates_sha256"]),
                "decoded sparse coordinates disagree")
        sample_controls(sparse, modulus, inputs)
        result = subprocess.run([args.census.resolve(), "--orbits", args.linear_coordinates,
                                 args.cubic_coordinates, sparse],
                                input=" ".join(map(str, (modulus, *PRIMES)))+"\n", text=True,
                                check=True, stdout=subprocess.PIPE,
                                env={**os.environ, "OMP_NUM_THREADS": str(args.threads)})
        verify_report(result.stdout)
        if args.export_sparse:
            shutil.copyfile(sparse, args.export_sparse)


if __name__ == "__main__":
    main()
