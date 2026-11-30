"""Certify a partial cofactor rank while the repaired cubic solver is running.

Run with CPython 3.11, NumPy, SymPy and python-flint 0.9.0. For a solver
work directory containing at least 16384 committed pairs of moments, use

    python scripts/check_1229_seroussi_cubic_fibre_prefix.py WORK --dimension 8192

Use --check to verify the cached rows by multiplication alone. A larger
dimension automatically extends the saved rows. --finish in the cofactor
solver can use the resulting krylov-C.pade file for the full recurrence.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from flint import ctx
import numpy as np

from check_1229_seroussi_cubic_fibre_cofactor import C, N, WIDTH, controls_digest, write_factor_receipt
from check_1229_seroussi_cubic_fibre_system import read_record
from height_two_cofactor.prefix import ProperFactor, prepare


def certify(work, dimension, check):
    if not 1 < dimension < N:
        raise ValueError(f"the partial dimension must be between 2 and {N-1}")
    with (work / "krylov-C.state").open("rb") as state:
        committed, = struct.unpack("<I", state.read(4))
    if not 2*dimension <= committed <= 2*N:
        raise ValueError(f"need {2*dimension} committed moment pairs, found {committed}")
    with (work / "krylov-C.stream").open("rb") as stream:
        pairs = stream.read(4*dimension*WIDTH)
    if len(pairs) != 4*dimension*WIDTH:
        raise ValueError("the committed moment prefix is truncated")
    data = np.frombuffer(pairs, dtype=f"V{WIDTH}").reshape(-1, 2)
    record = read_record(True)
    with np.load(work / "controls-C.npz", allow_pickle=False) as controls:
        if (controls_digest(controls) != record["cofactor_cpu_controls_sha256"]
                or data[:3].tobytes() != controls["moments"][:, ::-1].tobytes()):
            raise ValueError("the stream does not match the repaired matrix CPU controls")
    for minor in [record["cofactor_minor"], *record.get("cofactor_extensions", [])]:
        if len(data) >= minor["moment_count"]:
            first = data[:minor["moment_count"], 0].tobytes()
            if sha256(first).hexdigest() != minor["ordinary_moments_sha256"]:
                raise ValueError("the moments disagree with a published cofactor minor")

    checkpoint = work / "krylov-C.pade"
    prior = None
    if checkpoint.exists() and not check:
        with checkpoint.open("rb") as source:
            source.seek(32)
            previous, = struct.unpack("<I", source.read(4))
        if previous > dimension:
            raise ValueError(f"a larger checkpoint of dimension {previous} already exists")
        check = previous == dimension
        prior = None if check else checkpoint

    with TemporaryDirectory(dir=work) as scratch:
        ordinary = Path(scratch) / "ordinary.bin"
        with ordinary.open("wb") as output:
            output.write(struct.pack("<II", N, 2*N))
            output.write(data[:, 0].tobytes())
        prepare(ordinary, checkpoint, dimension, C, WIDTH, check=check, prior=prior)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path)
    parser.add_argument("--dimension", type=int, required=True)
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    ctx.threads = args.threads
    try:
        certify(args.work_dir, args.dimension, args.check)
    except ProperFactor as failure:
        write_factor_receipt(args.work_dir, failure)


if __name__ == "__main__":
    main()
