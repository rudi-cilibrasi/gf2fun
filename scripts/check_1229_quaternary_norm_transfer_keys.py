"""Compare shifted quaternary norms with all products and quotients of two conjugates of each sparse root.

Supply the C++ trace backend, the projected-images.bin and .identity files
from check_1229_conjugate_power_transfers.py, and the ordered normal coordinates.
The signed norm archive can be reconstructed from the field and fibre backends,
or supplied as a checksummed packed cache. Working memory is about 4 GiB.
"""
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from check_1229_conjugate_power_transfers import COLUMNS, PAIRS, RECEIPT, WORD, digest
from check_1229_quaternary_fibre_logs import RECEIPT as FIBRE_RECEIPT, catalogue
from check_1229_quaternary_two_factor_search import CYCLOTOMIC, anchors, canonical
from check_1229_sparse_root_products import field_value
from check_degree_1229 import GROUP, KNOWN
from check_factor_base import DATA

SHIFTS = [*range(-16, 17), -234060, 234060]
SIGNED_DIGEST = "c28d0e221bfbed8a6b3387e6913abc59c3040be3d7f6983a655d11adf722a770"
WIDTH = 312


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("identities", type=Path)
    parser.add_argument("coordinates", type=Path)
    parser.add_argument("--signed-cache", type=Path)
    parser.add_argument("--field-backend", type=Path)
    parser.add_argument("--fibre-backend", type=Path)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if args.jobs <= 0 or (not args.signed_cache and not (args.field_backend and args.fibre_backend)):
        parser.error("use positive --jobs and either --signed-cache or both preparation backends")
    backend = args.backend.resolve()
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    expected = json.loads(RECEIPT.read_text())["projected"]["sha256"]
    coordinates = json.loads((DATA / "degree-1229-common-root-coordinates.json").read_text())
    if (digest(args.images) != expected["images"] or digest(args.identities) != expected["direct"]
            or digest(args.coordinates) != coordinates["sha256"]):
        raise ArithmeticError("incorrect projected fingerprints or coordinate file")
    images = np.memmap(args.images, dtype=WORD, mode="r", shape=(PAIRS, COLUMNS))
    identities = np.memmap(args.identities, dtype=WORD, mode="r", shape=(PAIRS,))
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        if args.signed_cache:
            signed = args.signed_cache.resolve()
        else:
            logs, _ = catalogue(json.loads(FIBRE_RECEIPT.read_text()), args.fibre_backend.resolve(), args.jobs)
            factors = sorted(logs)
            anchor, _ = anchors()
            entries = tmp / "exponents.txt"
            signed = tmp / "signed.bin"
            with entries.open("w") as stream:
                print(canonical(anchor), KNOWN, len(factors), file=stream)
                for key in factors:
                    print(key, logs[key], file=stream)
            subprocess.run([args.field_backend.resolve(), "prepare", entries, signed], env=env, check=True)
        if digest(signed) != SIGNED_DIGEST:
            raise ArithmeticError("incorrect signed quaternary norms")
        with args.coordinates.open("rb") as raw:
            root = field_value(raw, 0).pow_mod(KNOWN, CYCLOTOMIC)
        controls = tmp / "control.bin"
        with signed.open("rb") as source, controls.open("wb") as dest:
            dest.write(source.read(2 * WIDTH))
            for v in (root, root.pow_mod((1 << 43) - 1, CYCLOTOMIC)):
                for z in (v, v.pow_mod(GROUP - 1, CYCLOTOMIC)):
                    dest.write(canonical(z).to_bytes(WIDTH, "little"))
        shifts = tmp / "shifts.txt"
        output = tmp / "keys.bin"
        shifts.write_text("0\n")
        subprocess.run([backend, controls, shifts, output], env=env, check=True)
        rows = np.fromfile(output, dtype=WORD)
        if len(rows) != 3 or rows[1] != identities[0] or rows[2] != images[0, 2*(43-2)+1]:
            raise ArithmeticError("failed the sparse root or conjugate quotient control")
        shifts.write_text("".join(f"{s}\n" for s in SHIFTS))
        subprocess.run([backend, signed, shifts, output], env=env, check=True)
        probes = np.fromfile(output, dtype=WORD)
        if len(probes) != 245974 * len(SHIFTS):
            raise ArithmeticError("incomplete norm fingerprints")
        ordered = np.concatenate((identities, images.ravel()))
        ordered.sort()
        for start in range(0, len(probes), 300000):
            block = probes[start:start+300000]
            pos = np.searchsorted(ordered, block)
            found = (pos < len(ordered)) & (ordered[np.minimum(pos, len(ordered)-1)] == block)
            if found.any():
                idx = start + int(np.flatnonzero(found)[0])
                raise ArithmeticError(f"field verification required for norm row {idx//len(SHIFTS)}, "
                                      f"shift {SHIFTS[idx%len(SHIFTS)]}, key {int(probes[idx])}")
        print(f"Verified {len(probes):,} shifted norms against {len(ordered):,} sparse class entries.")

if __name__ == "__main__":
    main()
