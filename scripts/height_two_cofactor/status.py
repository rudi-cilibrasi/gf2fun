"""Inspect the committed scalar and inverse offsets without loading the full vector."""

import hashlib
import json
import struct
import numpy as np
from workspace import WORKSPACE


def check_prefix(path, count, digest):
    with path.open("rb") as fp:
        raw = fp.read(count)
    if len(raw) != count or hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"production prefix mismatch for {path}")


root = WORKSPACE / "cofactor"
dimension = 524800
state = root / "state.npz"
if state.exists():
    with np.load(state) as archive:
        assert str(archive["kind"]) == "moments"
        count = int(archive["j"])
    stream = root / "moments.bin"
    with stream.open("rb") as fp:
        assert struct.unpack("<II", fp.read(8)) == (dimension, 2 * dimension)
    assert stream.stat().st_size >= 8 + 120 * count
    if count >= 1024:
        check_prefix(
            stream,
            8 + 120 * 1024,
            "5ea79aaad2cbdc1b77980fb635cb0a3efae2ce00e25c8498583d5a4f402f16e9",
        )
    print(f"{count:,} of {2 * dimension:,} scalar moments committed")
    if (root / "target-window.json").exists():
        start = json.loads((root / "target-window.json").read_text())["start"]
        size = min(dimension, max(0, count - start))
        if size >= 1024:
            check_prefix(
                root / "target-moments.bin",
                120 * 1024,
                "43ee889963e9aa5fa12679d9871671e5efbcb2fca0dfc04cdf0322db6d19e4d8",
            )
        assert (root / "target-moments.bin").stat().st_size >= 120 * size
        print(
            f"{size:,} of {dimension:,} quartic projections committed at offset {start:,}"
        )
else:
    print("Awaiting the first 1,024-moment checkpoint.")
if (root / "inverse.npz").exists():
    with np.load(root / "inverse.npz") as archive:
        print(f"{int(archive['j']):,} inverse-Horner iterations remaining")
for name in (
    "coefficients.bin",
    "early-quartic.json",
    "logs-C.npz",
    "verified-quartic.json",
    "verified-period-factors.json",
):
    if (root / name).exists():
        print(root / name)
