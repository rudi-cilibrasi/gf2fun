"""Verify the complete rank, determinant, and inverse polynomial on CPU.

Run with a completed height-two workspace and optionally --pade PATH to
use a full-dimensional Padé witness. Otherwise the last smaller checkpoint
can accelerate reconstruction. Requires numpy and python-flint 0.9.0.
"""

import argparse
import hashlib
import json
from math import gcd
from pathlib import Path
import struct
import sys
import tempfile

import numpy as np
from flint import ctx

from prefix import prepare, read_checkpoint

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
from check_degree_1229 import COFACTOR

RECEIPT = SCRIPTS.parent / "data/degree-1229-height-two-cofactor-rank.json"
N = 524800
WIDTH = 120


def require(ok, text):
    if not ok:
        raise ArithmeticError(text)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace", type=Path)
    p.add_argument("--pade", type=Path, help="completed dimension-524800 witness")
    p.add_argument("--threads", type=int, default=3)
    args = p.parse_args()
    ctx.threads = args.threads
    record = json.loads(RECEIPT.read_text())
    require(
        (record["dimension"], int(record["modulus"])) == (N, COFACTOR),
        "wrong rank parameters",
    )
    work = args.workspace / "cofactor"
    seq = work / "moments.bin"
    raw = seq.read_bytes()
    require(
        len(raw) == 8 + 2 * N * WIDTH and struct.unpack_from("<II", raw) == (N, 2 * N),
        "incomplete scalar stream",
    )
    raw = raw[8:]
    require(
        record["scalar_moments"] == 2 * N and digest(raw) == record["moments_sha256"],
        "wrong scalar moments",
    )
    coefficients = (work / "coefficients.bin").read_bytes()
    require(
        len(coefficients) == record["inverse_coefficients_bytes"] == 4 + N * WIDTH
        and struct.unpack_from("<I", coefficients)[0] == N
        and digest(coefficients) == record["inverse_coefficients_sha256"],
        "wrong inverse data",
    )
    with tempfile.TemporaryDirectory() as tmp:
        path = args.pade or (Path(tmp) / "full.pade")
        if not args.pade:
            prior = seq.with_suffix(".bin.pade-prefix")
            previous_size = 0
            if prior.exists():
                with prior.open("rb") as stream:
                    previous_size = struct.unpack_from("<I", stream.read(36), 32)[0]
            if previous_size == N:
                path = prior
            else:
                prepare(
                    seq,
                    path,
                    N,
                    COFACTOR,
                    prior=prior if 0 < previous_size < N else None,
                )
        prepare(seq, path, N, COFACTOR, check=True)
        _, denominator = read_checkpoint(path, raw, WIDTH, COFACTOR, N + 1, N)
    require(len(denominator) == N + 1, "deficient verified denominator")
    p0 = denominator[0] * pow(denominator[-1], -1, COFACTOR) % COFACTOR
    scale = -pow(denominator[0], -1, COFACTOR)
    for j, entry in enumerate(denominator[1:]):
        start = 4 + j * WIDTH
        if (scale * entry) % COFACTOR != int.from_bytes(
            coefficients[start : start + WIDTH], "little"
        ):
            raise ArithmeticError(
                f"inverse coefficient {j} differs from the certified recurrence"
            )
    # N is even, so the constant of the monic characteristic polynomial equals det(A).
    require(
        gcd(p0, COFACTOR) == 1 and p0 == int(record["scaled_determinant"]),
        "wrong determinant",
    )
    model = args.workspace / "model.npz"
    require(
        digest(model.read_bytes()) == record["model_sha256"],
        "unexpected selected matrix data",
    )
    with np.load(model) as matrix:
        diag = matrix["diag"]
        require(diag.shape == (N,), "wrong diagonal size")
        product = 1
        for v in diag:
            product = product * int(v) % COFACTOR
    require(product == int(record["diagonal_product"]), "wrong diagonal product")
    unscaled = p0 * pow(product, -1, COFACTOR) % COFACTOR
    require(
        unscaled == int(record["unscaled_determinant"]), "wrong unscaled determinant"
    )
    print(
        f"Verified full rank {N:,}, both determinants and all {N:,} inverse coefficients."
    )


if __name__ == "__main__":
    main()
