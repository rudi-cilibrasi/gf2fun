"""Verify the degree-32 descriptions of the two degree-1229 sparse roots.

Pass the compiled frontier, dyadic and numerator backends in that order.
Build the frontier backend with
c++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_q256_frontier.cpp -o /tmp/frontier.
OMP_NUM_THREADS controls the number of independent labels verified in parallel.
--mask-directory reuses the sorted, big-endian eight-byte mask files from
a previous --multiply-third run. Call the files product and seroussi.
The default rebuilds each projectivity from the uniform finite search bounds.
"""

import argparse
import gzip
import hashlib
import json
import lzma
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check_1229_q256_dyadic import verified_cases
from check_factor_base import DATA


def select_frontier(source, selected, direct):
    """Remove the sorted degree-256 numerator inputs from the verified third-level product."""
    import numpy as np

    if source.stat().st_size != 8*36038100:
        raise ArithmeticError("incorrect full degree-64 mask file length")
    direct = np.array(sorted(direct), dtype=np.uint64)
    if len(direct) != 68644:
        raise ArithmeticError("incorrect earlier numerator mask count")
    digest = hashlib.sha256()
    removed = 0
    previous = None
    with source.open("rb") as stream, selected.open("wb") as out:
        while data := stream.read(8*524288):
            masks = np.frombuffer(data, dtype=">u8")
            if (previous is not None and previous >= int(masks[0])) or np.any(masks[1:] <= masks[:-1]):
                raise ArithmeticError("full mask list is not strictly increasing")
            previous = int(masks[-1])
            end = int(np.searchsorted(direct, previous, side="right"))
            keep = np.ones(len(masks), dtype=bool)
            if end > removed:
                subset = direct[removed:end]
                indices = np.searchsorted(masks, subset)
                if np.any(indices == len(masks)) or not np.array_equal(masks[indices], subset):
                    raise ArithmeticError("an earlier degree-64 factor is missing")
                keep[indices] = False
            raw = masks[keep].tobytes()
            out.write(raw)
            digest.update(raw)
            removed = end
    if removed != 68644 or selected.stat().st_size != 8*35969456:
        raise ArithmeticError("incorrect new frontier size")
    return digest.hexdigest()


def check(backend, directory, temporary, index_directory):
    manifest = json.loads((DATA / "degree-1229-q256-frontier.json").read_text())
    with gzip.open(DATA / "degree-1229-q256-numerator-descent.json.gz", "rt") as stream:
        numerator = json.load(stream)
    if set(manifest) != {"product", "seroussi"}:
        raise ArithmeticError("incorrect frontier cases")
    for name, metadata in manifest.items():
        selected, codes = temporary/"selected", temporary/"codes"
        previous = [int(row[0],16)-(1<<64) for row in numerator[name]]
        digest = select_frontier(directory/name, selected, previous)
        if digest != metadata["sorted_masks_sha256"]:
            raise ArithmeticError("the sorted frontier digest differs from the certificate")
        if index_directory is None:
            command = [backend, selected, "--search", str((metadata["largest_primary"]+31)//32),
                       str((metadata["largest_auxiliary"]+31)//32)]
        else:
            archive = index_directory / f"degree-1229-q256-frontier-{name}.xz"
            if hashlib.sha256(archive.read_bytes()).hexdigest() != metadata["archive_sha256"]:
                raise ArithmeticError("wrong interval archive digest")
            with lzma.open(archive, "rb") as source, codes.open("wb") as out:
                shutil.copyfileobj(source,out)
            command = [backend, selected, codes]
        result = subprocess.run(command, capture_output=True, text=True, check=True)
        actual = tuple(map(int,result.stdout.split()))
        expected = (metadata["direct"],metadata["one_quadratic"])
        if len(actual) != 2 or min(actual)<0 or sum(actual) != 35969456:
            raise ArithmeticError("incomplete degree-64 descent")
        if index_directory is not None and actual != expected:
            raise ArithmeticError("interval index counts disagree with the original search")
        print(f"{name}: {actual[0]:,} direct splits and {actual[1]:,} one-quadratic repairs "
              "on the complete new frontier.",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier_backend",type=Path)
    parser.add_argument("dyadic_backend",type=Path)
    parser.add_argument("numerator_backend",type=Path)
    parser.add_argument("--mask-directory",type=Path)
    parser.add_argument("--index-directory",type=Path,
                        help="use optional locally saved per-label trial bands")
    args = parser.parse_args()
    subprocess.run([sys.executable,Path(__file__).with_name("check_1229_q256_numerator.py"),
                    args.numerator_backend.resolve()],check=True)
    with tempfile.TemporaryDirectory() as tmp:
        temporary = Path(tmp)
        directory = args.mask_directory
        if directory is None:
            directory=temporary/"inputs"
            directory.mkdir()
            verified_cases(args.dyadic_backend.resolve(), True, True, directory)
        check(args.frontier_backend.resolve(),directory,temporary,args.index_directory)


if __name__ == "__main__":
    main()
