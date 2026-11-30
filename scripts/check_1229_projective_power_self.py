"""Cofactor power census for the three projective charts of every sparse root.

For the full census, build project_1229_sparse_power_charts.cpp and
check_1229_sparse_power_self.cpp with C++17, NTL and OpenMP. Supply those
executables with --projector and --scanner and a dedicated --work-dir. The
--sparse input is the sparse.bin exported by check_1229_sparse_norm_prime_orbits.py.
The default replay verifies the precise full-field identities and both counts. The
native bound defaults to 1229. Use --limit 255 to repeat the smaller census.
"""
import argparse
import array
from collections import Counter
import hashlib
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys

from check_1229_projection_classes import support_table
from check_degree_1229 import GROUP, KNOWN, N
from check_factor_base import DATA, modulus, polynomial

RECEIPT = DATA / "degree-1229-projective-power-self.json"
ROWS, CHARTS, BLOCK = 319583, 3, 2048


def charts(r, field):
    return r, r+1, (r+1)*r.xgcd(field)[1] % field


def model():
    models = json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
    return int(next(m for m in models if m["q"] == 1024)["modulus_hex"], 16)


def verify_links(record, field, supports, limit):
    roots = {}
    for entry in record["roots"]:
        row = entry["row"]
        r = polynomial(int(entry["coordinate"], 16))
        assert row not in roots and list(supports[row][:3]) == entry["taps"]
        assert modulus(N, entry["taps"]).compose_mod(r, field) == 0
        roots[row] = charts(r, field)
    pairs = []
    for link in record["links"]:
        lhs, rhs = link["left"], link["right"]
        if max(lhs[2], rhs[2]) > limit:
            continue
        left, right = [roots[row][chart].pow_mod(power, field) for row, chart, power in (lhs, rhs)]
        assert gcd(lhs[2], rhs[2]) == 1 and link["sign"] in (-1, 1) and 0 <= link["shift"] < N
        if link["sign"] < 0:
            right = right.xgcd(field)[1] % field
        assert left == right.pow_mod(1 << link["shift"], field)
        for multiplier in range(1, limit//max(lhs[2], rhs[2])+1, 2):
            pairs.append((CHARTS*lhs[0]+lhs[1], lhs[2]*multiplier,
                          CHARTS*rhs[0]+rhs[1], rhs[2]*multiplier))
    assert len(roots) == len({node[0] for e in record["links"] for node in (e["left"], e["right"])})
    assert len(pairs) == len(set(pairs))
    return sorted(pairs)


def controls(record, projected, supports):
    old = json.loads((DATA/"degree-1229-sparse-power-self.json").read_text())
    raw, original = hashlib.sha256(), hashlib.sha256()
    width = 160 * CHARTS
    with projected.open("rb") as stream:
        for first in range(0, ROWS, 1024):
            block = stream.read(min(ROWS-first, 1024)*width)
            assert len(block) == min(ROWS-first, 1024)*width
            raw.update(block)
            for offset in range(0, len(block), width):
                original.update(block[offset:offset+160])
        assert not stream.read(1)
        for row in (0, ROWS//2, ROWS-1):
            f = modulus(N, supports[row][:3])
            stream.seek(row*width)
            for z in charts(polynomial(2), f):
                claimed = polynomial(int.from_bytes(stream.read(160), "little"))
                assert claimed.degree() == N and claimed.compose_mod(z.pow_mod(KNOWN, f), f) == 0
    assert raw.hexdigest() == record["projective_polynomials_sha256"]
    assert original.hexdigest() == old["input_sha256"]


def native(args, record, run, supports, pairs):
    limit = args.limit
    directory = args.work_dir.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    projected = directory/"projective.poly"
    old = json.loads((DATA/"degree-1229-sparse-norm-prime-orbits.json").read_text())
    with args.sparse.open("rb") as source:
        assert hashlib.file_digest(source, "sha256").hexdigest() == old["inputs"]["sparse_generator_coordinates_sha256"]
        for entry in record["roots"]:
            source.seek(160*entry["row"])
            assert int.from_bytes(source.read(160), "little") == int(entry["coordinate"], 16)
    env = dict(os.environ, OMP_NUM_THREADS=str(args.threads))
    if not projected.exists():
        tmp = projected.with_suffix(".tmp")
        subprocess.run([args.projector.resolve(), args.sparse, tmp], input=f"{model()} {KNOWN}\n",
                       text=True, env=env, check=True)
        tmp.replace(projected)
    controls(record, projected, supports)
    blocks = directory/("blocks" if limit == 255 else f"blocks-{limit}")
    report = subprocess.run([args.scanner.resolve(), projected, blocks, str(limit), "--three-charts"],
                            env=env, text=True, capture_output=True, check=True)
    lines = ["hit " + " ".join(map(str, row)) for row in pairs]
    lines.append(f"entries {run['entries']} fingerprint pairs {run['fingerprint_pairs']} field pairs {len(pairs)}")
    assert report.stdout.splitlines() == lines
    digest = hashlib.sha256()
    for first in range(0, CHARTS*ROWS, BLOCK):
        data = (blocks/f"{limit}-{first}.sig").read_bytes()
        assert len(data) == min(CHARTS*ROWS-first, BLOCK)*((limit+1)//2)*8
        if sys.byteorder != "little":
            words = array.array("Q")
            words.frombytes(data)
            words.byteswap()
            data = words.tobytes()
        digest.update(data)
    assert digest.hexdigest() == run["signatures_le64_sha256"]
    print("Full native census, sparse monomial bank, sample local-field projections and trace digest passed.")


def check_grids(limit):
    height = limit + 1
    shifts = set()
    # A projected collision between the two linked labels forces the odd parts
    # to be a and 7a. Compare every possible absolute difference in the square.
    for x in range(1, height+1):
        x_twos = x & -x
        y = 7 * (x // x_twos)
        y_twos = 1
        while y <= height:
            shift = x_twos.bit_length() - y_twos.bit_length()
            scale = gcd(x, y)
            reduced = (1 << max(0, shift), 7 << max(0, -shift))
            assert (x//scale, y//scale) == reduced
            shifts.add(shift)
            y *= 2
            y_twos *= 2
    expected = set(range(1-(height//7).bit_length(), height.bit_length()))
    assert expected == shifts
    radius = (limit+3)//2
    assert [d for d in range(1, 2*radius+1) if d//(d & -d) > limit] == [limit+2]
    bad = (limit+2, -limit-2)
    assert all(z == 0 or abs(z) > 2*radius for x in bad for y in bad for z in (x+y, x-y))
    return len(shifts), (height+1)**2, (radius+1)**3-radius**3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sparse", "projector", "scanner", "work-dir"):
        parser.add_argument("--"+name, type=Path)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--limit", type=int, choices=(255, 1229), default=1229)
    args = parser.parse_args()
    options = (args.sparse, args.projector, args.scanner, args.work_dir)
    if args.threads < 1 or (any(options) and not all(options)):
        parser.error("the native replay requires all four paths")
    record = json.loads(RECEIPT.read_text())
    supports = support_table()
    for limit in (255, 1229):
        run = record["runs"][str(limit)]
        pairs = verify_links(record, polynomial(model()), supports, limit)
        assert all(gcd(a, GROUP) == 1 for a in range(1, limit+1, 2))
        total = (limit+1)//2 * CHARTS * ROWS
        indices = Counter((i, a) for i, a, j, b in pairs)
        indices.update((j, b) for i, a, j, b in pairs)
        assert max(indices.values()) == 1
        assert run["entries"] == total and run["distinct_signed_orbits"] == total-len(pairs)
        assert run["distinct_field_values"] == (total-len(pairs))*2*N
        grid = check_grids(limit)
        assert grid == {255: (14, 66049, 50311), 1229: (18, 1515361, 1140217)}[limit]
        print(f"Through {limit}: {len(pairs)} repeated pairs, {total-len(pairs):,} signed classes; "
              "full-field identities passed.")
        if args.scanner and args.limit == limit:
            native(args, record, run, supports, pairs)


if __name__ == "__main__":
    main()
