"""Check the (6,246) height-two norm pair search for selected targets.

The default checks the targets in two fields and regenerates the scalar labels.
For the complete replay, build the native generator and existing orbit matcher
from the repository root (NTL, GMP, GF2X and an x86-64 CPU with PCLMUL):

    g++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_height_two_norm_pairs.cpp -lntl -lgmp -o /tmp/norm-bank
    g++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_quaternary_two_factor_search.cpp -lntl -lgmp -o /tmp/norm-orbits
    python scripts/check_1229_height_two_norm_pairs.py --generator /tmp/norm-bank --scanner /tmp/norm-orbits --work-dir /tmp/norm-pairs

With 8 CPU workers the scan takes several minutes and uses about 13 GiB RAM.
The working directory needs about 0.8 GiB. Validated norm banks are reused.
Pass --seroussi to search for the Seroussi root and its complementary norm.
Python requires python-flint. No previously generated search inputs are needed.
"""

import argparse
import array
import csv
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import mask_of

CERTIFICATE = DATA / "degree-1229-height-two-norm-pairs.json"
CONDUCTOR = 2 * N + 1
CYCLOTOMIC = polynomial((1 << CONDUCTOR) - 1)
WIDTH = 8 * ((CONDUCTOR + 63) // 64)
Q = 1024
SIZE = (Q * Q + Q) // 2


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def load_json(name):
    return json.loads((DATA / name).read_text())


def labels():
    powers = [1]
    for _ in range(1, Q - 1):
        value = powers[-1] << 1
        powers.append(value ^ 0x409 if value & Q else value)
    logs = {x: j for j, x in enumerate(powers)}
    require(len(logs) == Q - 1, "incorrect constant-field generator")
    artin = {0} | {powers[(2 * j) % (Q - 1)] ^ x for j, x in enumerate(powers)}
    require(len(artin) == Q // 2, "incorrect Artin–Schreier image")
    # X²+s X+m represents an irreducible over F_q exactly when
    # m/s² is outside the Artin–Schreier image. s=0 gives the real orbits.
    out = array.array("I")
    for s in range(Q):
        for m in range(Q):
            if s == 0 or (m and powers[(logs[m] - 2 * logs[s]) % (Q - 1)] not in artin):
                out.append(s * Q + m)
    require(len(out) == SIZE and out.itemsize == 4, "incorrect orbit labels")
    if sys.byteorder != "little":
        out.byteswap()
    return out.tobytes()


def targets(cert, field):
    f = polynomial(int(field["modulus_hex"], 16))
    period = polynomial(int(field["period_hex"], 16))
    basis = []
    for _ in range(N):
        basis.append(period)
        period = period * period % f
    pows = [pow(2, j, CONDUCTOR) for j in range(N)]
    points = load_json("degree-1229-quadratic-elliptic-orders.json")["rows"]
    result = {}
    require(
        {k: tuple(v["taps"]) for k, v in cert["targets"].items()}
        == {"r": (221, 442, 504), "lift99": (461, 1220, 1226)},
        "incorrect targets",
    )
    indexed = {row["row"]: row for row in cert["targets"].values()}
    with gzip.open(DATA / "degree-1229-irreducible-supports.csv.gz", "rt") as source:
        for j, entry in enumerate(csv.DictReader(source)):
            if j in indexed:
                row = indexed.pop(j)
                taps = tuple(int(entry[k]) for k in ("a", "b", "c"))
                require(
                    row["side"] in (0, 1)
                    and tuple(row["taps"])
                    == (tuple(N - h for h in reversed(taps)) if row["side"] else taps),
                    "incorrect support census row or reciprocal orientation",
                )
                if not indexed:
                    break
    require(not indexed, "missing support census row")
    for name, row in cert["targets"].items():
        d = int(row["gauss_normal_hex"], 16)
        require(0 < d < 1 << N, "invalid Gauss-normal coordinates")
        x, cyc = polynomial(0), 0
        for j, h in enumerate(pows):
            if d >> j & 1:
                x += basis[j]
                cyc |= (1 << h) | (1 << (CONDUCTOR - h))
        y = polynomial(cyc) % CYCLOTOMIC
        p = modulus(N, tuple(row["taps"]))
        require(
            p.compose_mod(x, f) == 0 and p.compose_mod(y, CYCLOTOMIC) == 0,
            "target fails its pentanomial",
        )
        if name == "r":
            (record,) = (t for t in points if t["canonical_taps"] == row["taps"])
            require(x == polynomial(int(record["root_hex"], 16)), "incorrect elliptic generator")
        image = y.pow_mod(KNOWN, CYCLOTOMIC)
        require(image != 1 and image.pow_mod(COFACTOR, CYCLOTOMIC) == 1, "invalid projection")
        result[name] = image
        result["inverse-" + name] = image.xgcd(CYCLOTOMIC)[1] % CYCLOTOMIC
    return result


def seroussi_targets(field):
    from check_1229_quartic_norm_logs import power_basis

    f = polynomial(int(field["modulus_hex"], 16))
    period = polynomial(int(field["period_hex"], 16))
    convert, _ = power_basis(period, f)
    cyclotomic_period = polynomial(2) + polynomial(1 << (CONDUCTOR - 1))
    generator = polynomial(convert(2)).compose_mod(cyclotomic_period, CYCLOTOMIC)
    require(f.compose_mod(generator, CYCLOTOMIC) == 0 and
            period.compose_mod(generator, CYCLOTOMIC) == cyclotomic_period % CYCLOTOMIC,
            "incorrect common-field embedding")
    r = polynomial(int(field["sparse_root_hex"]["seroussi"], 16))
    require(modulus(N, (2, 6, 15)).compose_mod(r, f) == 0, "incorrect sparse root")
    bridge = load_json("degree-1229-height-two-gauss-bridge.json")
    norms = {row["name"]: polynomial(int(row["power_basis_hex"], 16)) for row in bridge["elements"]}
    exponent = int(load_json("degree-1229-height-two-quartic-cofactor.json")["cofactor_exponent_to_anchor"])
    alpha = 10 << 643
    complement = r.pow_mod(alpha, f) * norms["quartic"].xgcd(f)[1] % f
    result = {}
    for name, target in (("seroussi", r), ("complement", complement)):
        projected = target.pow_mod(KNOWN, f).compose_mod(generator, CYCLOTOMIC)
        require(projected != 1 and projected.pow_mod(COFACTOR, CYCLOTOMIC) == 1, "incorrect projection")
        result[name] = projected
        result["inverse-" + name] = projected.xgcd(CYCLOTOMIC)[1] % CYCLOTOMIC
    w = norms["W0"].compose_mod(generator, CYCLOTOMIC).pow_mod(KNOWN, CYCLOTOMIC)
    require(result["complement"] * w.pow_mod(exponent, CYCLOTOMIC) % CYCLOTOMIC ==
            result["seroussi"].pow_mod(alpha, CYCLOTOMIC), "incorrect projected complement")
    return result


def digest(path):
    with path.open("rb") as fp:
        return hashlib.file_digest(fp, "sha256").hexdigest()


def valid(path, size, fingerprint):
    return path.is_file() and path.stat().st_size == size and digest(path) == fingerprint


def model_parameters(field, model_id):
    with gzip.open(DATA / "degree-1229-height-two-models.json.gz", "rt") as fp:
        models = json.load(fp)["models"]
    (model,) = (r for r in models if (r["u"], r["v"]) == tuple(model_id))
    values = [
        int(model[k], 16)
        for k in (
            "binary_modulus_hex",
            "constant_generator_hex",
            "period_hex",
            "certified_generator_hex",
        )
    ]
    values.extend((int(field["modulus_hex"], 16), int(field["period_hex"], 16), KNOWN))
    return values


def norm_banks(generator, work, field, label_data, cert, env):
    values = model_parameters(field,cert["model"])
    positive, signed = work / "positive.bin", work / "signed.bin"
    hashes = cert["sha256"]
    if valid(positive, SIZE * WIDTH, hashes["positive"]) and valid(
        signed, 2 * SIZE * WIDTH, hashes["signed"]
    ):
        return positive, signed
    label_file = work / "labels.bin"
    label_file.write_bytes(label_data)
    pos_tmp, signed_tmp = work / "positive.tmp", work / "signed.tmp"
    subprocess.run(
        [generator, label_file, pos_tmp, signed_tmp],
        input=" ".join(map(str, values)) + "\n",
        text=True,
        env=env,
        check=True,
    )
    require(
        valid(pos_tmp, SIZE * WIDTH, hashes["positive"])
        and valid(signed_tmp, 2 * SIZE * WIDTH, hashes["signed"]),
        "incorrect projected norm banks",
    )
    pos_tmp.replace(positive)
    signed_tmp.replace(signed)
    return positive, signed


def canonical(x):
    return mask_of(x + CYCLOTOMIC if x[0] else x)


def element(stream, i):
    stream.seek(WIDTH * i)
    raw = stream.read(WIDTH)
    require(len(raw) == WIDTH, "short norm record")
    return polynomial(int.from_bytes(raw, "little")) % CYCLOTOMIC


def scan(scanner, work, positive, signed, images, controls, env):
    # For each sign of each genuine target, plant one probe with a prescribed
    # full-field match. These four records follow all genuine probes.
    probes, target_file = work / "probes.bin", work / "targets.txt"
    shutil.copyfile(signed, probes)
    expected = []
    with positive.open("rb") as bank, probes.open("ab") as fp:
        for h, (name, t, k, b) in enumerate(controls):
            require(name in images and 0 <= t < N and 0 <= b < N and 0 <= k < SIZE, "invalid control")
            rhs = element(bank, k).pow_mod(1 << b, CYCLOTOMIC)
            left = images[name].pow_mod(1 << t, CYCLOTOMIC)
            probe = rhs * left.xgcd(CYCLOTOMIC)[1] % CYCLOTOMIC
            require(probe * left % CYCLOTOMIC == rhs, "invalid planted product")
            fp.write(canonical(probe).to_bytes(WIDTH, "little"))
            expected.append((name, t, 2 * SIZE + h, k, b))
    require(Counter(r[0] for r in expected) == Counter(images.keys()), "missing target control")
    with target_file.open("w") as fp:
        print(1, file=fp)
        for name, y in images.items():
            print(name, canonical(y), file=fp)
    with (work / "native.hits").open("w") as hits, (work / "native.log").open("w") as log:
        subprocess.run(
            [scanner, "scan", positive, target_file, probes],
            env=env,
            stdout=hits,
            stderr=log,
            check=True,
        )
    native_log = (work / "native.log").read_text()
    native_hits = (work / "native.hits").read_text()
    require(
        re.search(rf"^index {SIZE * N} in [0-9.]+ seconds$", native_log, re.MULTILINE),
        "incomplete orbit dictionary",
    )
    observed = []
    with positive.open("rb") as bank, probes.open("rb") as inputs:
        for line in native_hits.splitlines():
            name, *data = line.split()
            t, i, k, b = map(int, data)
            require(
                name in images
                and 0 <= t < N
                and 0 <= b < N
                and 0 <= k < SIZE
                and 0 <= i < 2 * SIZE + len(expected),
                "out-of-range match",
            )
            require(
                images[name].pow_mod(1 << t, CYCLOTOMIC) * element(inputs, i) % CYCLOTOMIC
                == element(bank, k).pow_mod(1 << b, CYCLOTOMIC),
                "failed independent FLINT product",
            )
            observed.append((name, t, i, k, b))
    require(Counter(observed) == Counter(expected), "unexpected norm-pair matches or missing controls")
    for name in images:
        pattern = rf"^{name} {(2 * SIZE + len(expected)) * N} probes 1 matches \d+ hash collisions in [0-9.]+ seconds$"
        require(re.search(pattern, native_log, re.MULTILINE), "incomplete signed-target scan")
    print(native_log, end="")
    print(f"Verified all {len(expected)} planted identities. No genuine projected norm-pair matches.")


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--generator", type=Path)
    ap.add_argument("--scanner", type=Path)
    ap.add_argument("--work-dir", type=Path)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--seroussi", action="store_true", help="test the Seroussi root and complementary norm")
    args = ap.parse_args()
    requested = (args.generator, args.scanner, args.work_dir)
    if any(requested) and not all(requested):
        ap.error("the full replay requires --generator, --scanner and --work-dir")
    if args.threads <= 0:
        ap.error("--threads must be positive")
    cert = json.loads(CERTIFICATE.read_text())
    require(
        cert["model"] == [6, 246] and cert["norm_count"] == SIZE and KNOWN * COFACTOR == GROUP,
        "incorrect model or projector",
    )
    (field,) = (r for r in load_json("degree-1229-frobenius-models.json") if r["q"] == Q)
    images = seroussi_targets(field) if args.seroussi else targets(cert, field)
    controls = cert["controls"]
    if args.seroussi:
        names = dict(zip(("r", "inverse-r", "lift99", "inverse-lift99"), images, strict=True))
        controls = [[names[key], *indices] for key, *indices in controls]
    data = labels()
    require(hashlib.sha256(data).hexdigest() == cert["sha256"]["labels"], "incorrect label ordering")
    print(f"Checked the targets in two fields and all {SIZE} scalar labels.", flush=True)
    if args.generator:
        args.work_dir.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, OMP_NUM_THREADS=str(args.threads))
        positive, signed = norm_banks(args.generator.resolve(), args.work_dir, field, data, cert, env)
        scan(args.scanner.resolve(), args.work_dir, positive, signed, images, controls, env)


if __name__ == "__main__":
    main()
