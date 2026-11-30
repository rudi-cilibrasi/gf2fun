"""Cofactor power census for the three projective charts of every sparse root.

For the full census, build project_1229_sparse_power_charts.cpp and
check_1229_sparse_power_self.cpp with C++17, NTL and OpenMP. Supply those
executables with --projector and --scanner and a dedicated --work-dir. The
--sparse input is the sparse.bin exported by check_1229_sparse_norm_prime_orbits.py.
The default replay verifies the precise full-field identities and counts.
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
ROWS, CHARTS, LIMIT, BLOCK = 319583, 3, 255, 2048


def charts(r, field):
    return r, r+1, (r+1)*r.xgcd(field)[1] % field


def model():
    models = json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
    return int(next(m for m in models if m["q"] == 1024)["modulus_hex"], 16)


def verify_links(record, field, supports):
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
        left, right = [roots[row][chart].pow_mod(power, field) for row, chart, power in (lhs, rhs)]
        assert gcd(lhs[2], rhs[2]) == 1 and link["sign"] in (-1, 1) and 0 <= link["shift"] < N
        if link["sign"] < 0:
            right = right.xgcd(field)[1] % field
        assert left == right.pow_mod(1 << link["shift"], field)
        for multiplier in range(1, LIMIT//max(lhs[2], rhs[2])+1, 2):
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


def native(args, record, supports, pairs):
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
    blocks = directory/"blocks"
    report = subprocess.run([args.scanner.resolve(), projected, blocks, str(LIMIT), "--three-charts"],
                            env=env, text=True, capture_output=True, check=True)
    lines = ["hit " + " ".join(map(str, row)) for row in pairs]
    lines.append(f"entries {record['entries']} fingerprint pairs {record['fingerprint_pairs']} field pairs {len(pairs)}")
    assert report.stdout.splitlines() == lines
    digest = hashlib.sha256()
    for first in range(0, CHARTS*ROWS, BLOCK):
        data = (blocks/f"{LIMIT}-{first}.sig").read_bytes()
        assert len(data) == min(CHARTS*ROWS-first, BLOCK)*((LIMIT+1)//2)*8
        if sys.byteorder != "little":
            words = array.array("Q")
            words.frombytes(data)
            words.byteswap()
            data = words.tobytes()
        digest.update(data)
    assert digest.hexdigest() == record["signatures_le64_sha256"]
    print("Full native census, sparse monomial bank, sample local-field projections and trace digest passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sparse", "projector", "scanner", "work-dir"):
        parser.add_argument("--"+name, type=Path)
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    options = (args.sparse, args.projector, args.scanner, args.work_dir)
    if args.threads < 1 or (any(options) and not all(options)):
        parser.error("the native replay requires all four paths")
    record = json.loads(RECEIPT.read_text())
    supports = support_table()
    pairs = verify_links(record, polynomial(model()), supports)
    assert all(gcd(a, GROUP) == 1 for a in range(1, LIMIT+1, 2))
    total = (LIMIT+1)//2 * CHARTS * ROWS
    multiplicities = Counter((i, a) for i, a, j, b in pairs)
    multiplicities.update((j, b) for i, a, j, b in pairs)
    assert max(multiplicities.values()) == 1
    assert record["entries"] == total and record["distinct_signed_orbits"] == total-len(pairs)
    assert record["distinct_field_values"] == (total-len(pairs))*2*N
    print(f"{len(record['links'])} reduced relations, {len(pairs)} repeated pairs, "
          f"{record['distinct_signed_orbits']:,} signed classes; full-field identities passed.")
    if args.scanner:
        native(args, record, supports, pairs)


if __name__ == "__main__":
    main()
