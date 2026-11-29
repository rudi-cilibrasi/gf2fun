"""Compare projected sparse roots with all quaternary fractional linear norms.

Pass the executables built from check_1229_quaternary_two_factor_search.cpp
and check_1229_quaternary_mobius_norms.cpp, then the ordered normal-basis
archive written by check_1229_common_roots.py --write-coordinates. The scan
uses about 4.5 GiB. The default also checks all products of two endpoints.
With --catalogue-fibres FIBRE_BACKEND, instead compare all same-shift
quotients and products of the entire 245,974-place catalogue and the unit.
"""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from collections import Counter

from check_1229_quaternary_fibre_logs import RECEIPT, catalogue
from check_1229_quaternary_pencils import Constants
from check_1229_quaternary_two_factor_search import CYCLOTOMIC, anchors, canonical
from check_degree_1229 import COFACTOR, KNOWN, N
from check_factor_base import DATA


TABLE_DIGESTS = {
    9: "de00485ce9252a3bcf39ba12ff247ab63aa3944ca9c5b5a9043e703606ba9115",
    10: "893a8aa5223eff08360a3dccac5f71b54436efddaa18f57892c6512d31ba0ac3",
}
SIGNED_DIGESTS = {
    0: "317498c3dcf3ee3f07872a48568d8078af4a6cae377cca47e191d02136fb450d",
    9: "6a2ab279882c600bff5deff6cbdab8cca774919fb3d01161fd1502670f281852",
    10: "04395541ffb8874a4cafaf9a0491a3de085628c37a38ade8966869ceee40f45f",
}
PROJECTED_DIGEST = "b12778b7bfa0c4933338c282425f4f745376bb7c3b00accf65160b3b97671aaa"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def endpoints(m):
    q = 1 << m
    raw = gzip.decompress((DATA/f"degree-1229-q{q}-quaternary-logs.csv.gz").read_bytes())
    if hashlib.sha256(raw).hexdigest() != TABLE_DIGESTS[m]:
        raise ArithmeticError("ordinary norm logarithm archive checksum failed")
    field = Constants(q)
    rows = [(int(r["mask"], 0), int(r["exponent"]))
            for r in csv.DictReader(io.StringIO(raw.decode()))]
    if ([point for point, _ in rows] != list(field.labels)
            or any(not 0 <= e < COFACTOR for _, e in rows)):
        raise ArithmeticError("incorrect quaternary endpoints")
    return [("infinity", 0), *((str(point), m*e % COFACTOR) for point, e in rows)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("field_backend", type=Path)
    parser.add_argument("pair_backend", type=Path)
    parser.add_argument("coordinates", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--catalogue-fibres", type=Path, metavar="FIBRE_BACKEND",
                        help="check pairs from the entire derived and ordinary place catalogue")
    parser.add_argument("--quotients-only", action="store_true")
    parser.add_argument("--projected-cache", type=Path,
                        help="reuse the packed sparse projections after verifying their recorded checksum")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    field_backend, pair_backend = args.field_backend.resolve(), args.pair_backend.resolve()
    ref = json.loads((DATA/"degree-1229-common-root-coordinates.json").read_text())
    if ref["count"] != 639166 or digest(args.coordinates) != ref["sha256"]:
        raise ArithmeticError("wrong normal-basis coordinate archive")
    anchor, _ = anchors()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        sparse = args.projected_cache or (work/"sparse.bin")
        if args.projected_cache is None:
            subprocess.run([field_backend, "sparse", args.coordinates, sparse],
                           input=f"{KNOWN}\n", text=True, env=env, check=True)
        if digest(sparse) != PROJECTED_DIGEST:
            raise ArithmeticError("wrong projected sparse catalogue")
        if args.catalogue_fibres:
            logs, _ = catalogue(json.loads(RECEIPT.read_text()), args.catalogue_fibres.resolve(), args.jobs)
            if len(logs) != 245974 or logs.get(4) != 1:
                raise ArithmeticError("incomplete two-factor norm catalogue")
            points = {0: [("unit", 0), *((hex(p), logs[p]) for p in sorted(logs))]}
        else:
            points = {m: endpoints(m) for m in (9, 10)}
        files = []
        for m in points:
            text, packed = work/f"m{m}.txt", work/f"m{m}.bin"
            with text.open("w") as output:
                print(canonical(anchor), KNOWN, len(points[m]), file=output)
                for i, (_, exponent) in enumerate(points[m], 1):
                    print(i, exponent, file=output)
            subprocess.run([field_backend, "prepare", text, packed], env=env, check=True)
            if digest(packed) != SIGNED_DIGESTS[m]:
                raise ArithmeticError("wrong signed endpoint powers")
            files.append(packed)
        selector = ["generic"] if args.catalogue_fibres else []
        cmd = [pair_backend, *selector, sparse, *files, "quotients" if args.quotients_only else "both"]
        output = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE, check=True).stdout
        finished = set()
        identity_checked = False
        hits = 0
        pair_hits = Counter()
        for line in output.splitlines():
            cells = line.split()
            if cells == ["identity-checked"] and not identity_checked:
                identity_checked = True
            elif cells[0] == "identity" and len(cells) == 3:
                hits += 1
                print("Projected identity at sparse index and Frobenius shift", *cells[1:])
            elif cells[0] == "match" and len(cells) == 7:
                m, product, i, j, root, shift = map(int, cells[1:])
                pair_hits[m, product] += 1
                name_i, log_i = points[m][i]
                name_j, log_j = points[m][j]
                logarithm = (log_i + (1 if product else -1)*log_j)*pow(2, -shift, COFACTOR) % COFACTOR
                with sparse.open("rb") as stream:
                    stream.seek(root*312)
                    encoded = int.from_bytes(stream.read(312), "little")
                value = anchor.pow_mod(KNOWN*logarithm, CYCLOTOMIC)
                if canonical(value) != encoded:
                    raise ArithmeticError("recovered root logarithm fails its exact field equality")
                print(f"m={m} endpoints {name_i},{name_j}, sparse index {root}, log {logarithm}")
                hits += 1
            elif cells[0] == "complete" and len(cells) == 6:
                m, product, scanned, filtered, exact = map(int, cells[1:])
                size = len(points[m])
                if (scanned != size*(size+(1 if product else -1))//2
                        or not 0 <= filtered <= scanned or exact != pair_hits[m, product] or (m, product) in finished):
                    raise ArithmeticError("inconsistent search totals")
                finished.add((m, product))
                print(line)
            else:
                raise ArithmeticError(f"unrecognized search output {line}")
        modes = (0,) if args.quotients_only else (0, 1)
        if finished != {(m, mode) for m in points for mode in modes} or not identity_checked:
            raise ArithmeticError("incomplete pair search")
        if hits:
            raise ArithmeticError(f"{hits} genuine matches require updating the exclusion")
        print(f"Verified {639166*N:,} signed sparse Frobenius roots with no matches.")


if __name__ == "__main__":
    main()
