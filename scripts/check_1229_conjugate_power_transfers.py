"""Classify products and quotients of conjugates of every degree-1229 pentanomial root.

Build the adjacent C++17 program with NTL, GMP and OpenMP. Run this driver with
NumPy and python-flint. Supply the coordinates from check_1229_common_roots.py
(--write-coordinates) and the directory from check_1229_real_projective_logs.py
(--export). Each projection uses about 3.2 GB disk and 4 GB working memory.
--check-existing checks the archived digests and reruns all comparisons.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_factor_base_orders import extended_table, read_table
from check_1229_power_images import SOURCE, TARGET
from check_1229_sparse_frobenius import support_table
from check_1229_terminal_census import RECORD, TABLES, catalogue
from check_degree_1229 import GROUP, KNOWN, N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


PAIRS = 319_583
COLUMNS = 2 * (N // 2 - 1)
REFERENCE_COUNT = 1_371_528
RECEIPT = DATA / "degree-1229-conjugate-power-transfers.json"
WORD = np.dtype("<u8")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build_references(logs, path):
    model, linear = read_table()
    old = set(extended_table(linear))
    for _, source, count, sha in TABLES:
        old.update(p for p, _, _ in RECORD.iter_unpack(catalogue(source, count, sha)))
    evidence = json.loads((DATA / "degree-1229-real-projective-log-census.json").read_text())
    singles = logs / "individual-logs.txt"
    pairs = logs / "pair-logs.txt"
    if digest(singles) != evidence["single_logs_sha256"] or digest(pairs) != evidence["pair_logs_sha256"]:
        raise ValueError("incorrect projective logarithm tables")
    with singles.open() as stream:
        extra = {int(line.split()[0]) for line in stream}
    with pairs.open() as stream:
        for line in stream:
            a, b, _ = map(int, line.split())
            extra.add(mask_of(polynomial(a) * polynomial(b)))
    extra.difference_update(old)
    if (len(old), len(extra)) != (1_304_685, 66_843):
        raise ArithmeticError("incorrect reference catalogue lengths")
    with TemporaryDirectory(dir=path.parent) as tmp:
        staging = Path(tmp) / path.name
        with staging.open("wb") as stream:
            for masks in (old, extra):
                for value in sorted(masks):
                    stream.write(value.to_bytes(154, "little"))
        staging.replace(path)
    return model


def repeated(sorted_keys):
    hits = []
    for start in range(0, len(sorted_keys) - 1, 2_000_000):
        end = min(len(sorted_keys) - 1, start + 2_000_000)
        left = sorted_keys[start:end]
        hits.append(left[left == sorted_keys[start + 1:end + 1]])
    return np.unique(np.concatenate(hits))


def shared(sorted_keys, others):
    positions = np.searchsorted(sorted_keys, others)
    positions = np.minimum(positions, len(sorted_keys) - 1)
    return np.unique(others[sorted_keys[positions] == others])


def suspects(image_path, identity_path, reference_path, projected):
    images = np.fromfile(image_path, dtype=WORD)
    direct = np.fromfile(identity_path, dtype=WORD)
    refs = np.fromfile(reference_path, dtype=WORD)
    if (len(images), len(direct), len(refs)) != (PAIRS * COLUMNS, PAIRS, REFERENCE_COUNT):
        raise ValueError("incomplete fingerprint arrays")
    images.sort()
    repeats = repeated(images)
    image_direct, image_ref = shared(images, direct), shared(images, refs)
    del images
    ordered = np.sort(direct)
    direct_ref = shared(ordered, refs)
    # Ordinary direct rows are already distinct irreducibles up to reciprocity.
    direct_repeats = repeated(ordered) if projected else np.empty(0, dtype=WORD)
    wanted = np.unique(np.concatenate([repeats, image_direct, image_ref]))
    buckets = defaultdict(list)
    with image_path.open("rb") as stream:
        for offset in range(0, PAIRS * COLUMNS, 1_000_000):
            chunk = np.fromfile(stream, dtype=WORD, count=1_000_000)
            for i in np.flatnonzero(np.isin(chunk, wanted)):
                row, column = divmod(offset + int(i), COLUMNS)
                buckets[int(chunk[i])].append(("image", row, 2 + column // 2, column % 2))
    wanted_direct = np.unique(np.concatenate([image_direct, direct_ref, direct_repeats]))
    for i in np.flatnonzero(np.isin(direct, wanted_direct)):
        buckets[int(direct[i])].append(("direct", int(i), 1, 1))
    for i in np.flatnonzero(np.isin(refs, np.union1d(image_ref, direct_ref))):
        buckets[int(refs[i])].append(("reference", int(i), 1, 1))
    stats = dict(zip(("image_duplicates", "image_to_direct", "image_to_reference",
                      "direct_to_reference", "direct_duplicates_checked"),
                     map(len, (repeats, image_direct, image_ref, direct_ref, direct_repeats))))
    return buckets, stats


def exact(backend, requests):
    run = subprocess.run([backend, "exact"], text=True, check=True, stdout=subprocess.PIPE,
                         input="".join(f"{field} {element} {exponent}\n" for field, element, exponent in requests))
    return [tuple(map(int, line.split())) for line in run.stdout.splitlines()]


def canonical(poly):
    return min(poly, int(f"{poly:0{N + 1}b}"[::-1], 2))


def verify(backend, buckets, projection, moduli, model, elements):
    groups = defaultdict(list)
    requests, labels = [], []
    with elements.open("rb") as stream:
        for fingerprint, entries in buckets.items():
            for kind, i, j, minus in entries:
                label = (kind, i, j, minus)
                if kind == "direct" and projection == 1:
                    groups[fingerprint, canonical(moduli[i])].append(label)
                    continue
                if kind == "reference":
                    stream.seek(154 * i)
                    field, value = model, int.from_bytes(stream.read(154), "little")
                else:
                    field, value = moduli[i], 2
                exponent = (1 << j) + 1 - 2 * minus
                requests.append((field, value, projection * exponent))
                labels.append((fingerprint, label))
    for (key, label), (independent, poly) in zip(labels, exact(backend, requests), strict=True):
        if key != independent:
            raise ArithmeticError(f"wrong normal-basis fingerprint for {label}")
        groups[key, canonical(poly)].append(label)
    return sorted(sorted(group) for group in groups.values()
                  if len(group) > 1 and any(entry[0] != "reference" for entry in group))


def mixed_multiplicities(backend, modulus, projection):
    # The two linked inverse-closed orbits are represented by r and r^7.
    requests = [(modulus, 2, projection * (1 + sign * (7 << j)) % GROUP)
                for j in range(N) for sign in (1, -1)]
    polys = Counter(canonical(poly) for _, poly in exact(backend, requests))
    if sum(polys.values()) != 2 * N:
        raise ArithmeticError("incomplete mixed products")
    return {str(m): count for m, count in sorted(Counter(polys.values()).items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("coordinates", type=Path)
    parser.add_argument("real_logs", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--projection", choices=["ordinary", "projected", "both"], default="both")
    parser.add_argument("--check-existing", action="store_true")
    args = parser.parse_args()
    if sys.byteorder != "little":
        parser.error("the native binary format requires a little-endian host")
    backend = args.backend.resolve()
    args.work.mkdir(exist_ok=True, parents=True)
    archive = json.loads(RECEIPT.read_text())
    coordinates = json.loads((DATA / "degree-1229-common-root-coordinates.json").read_text())
    if digest(args.coordinates) != coordinates["sha256"]:
        raise ValueError("incorrect common root coordinates")
    supports = [tuple(map(int, taps)) for taps in support_table().T]
    moduli = [1 + (1 << N) + sum(1 << t for t in taps) for taps in supports]
    elements = args.work / "elements.bin"
    model = build_references(args.real_logs, elements)
    if digest(elements) != archive["reference_element_sha256"]:
        raise ValueError("incorrect reference elements")
    source = supports.index(SOURCE)
    target = supports.index(tuple(N - i for i in reversed(TARGET)))
    expected = sorted([sorted([("direct", target, 1, 1), ("image", source, 3, 1)]),
                       sorted([("image", target, 3, 0), ("image", source, 6, 1)])])
    for name, k in [("ordinary", 1), ("projected", KNOWN)]:
        if args.projection not in (name, "both"):
            continue
        image = args.work / f"{name}-images.bin"
        refs = args.work / f"{name}-refs.bin"
        direct = Path(str(image) + ".identity")
        if not args.check_existing:
            subprocess.run([backend, "scan", args.coordinates, image, str(PAIRS), str(k)], check=True)
            subprocess.run([backend, "references", elements, refs, str(REFERENCE_COUNT), str(k), str(model)],
                           check=True)
        checksums = {key: digest(path) for key, path in (("images", image), ("direct", direct), ("refs", refs))}
        if checksums != archive[name]["sha256"]:
            raise ArithmeticError(f"{name} fingerprint arrays differ")
        buckets, stats = suspects(image, direct, refs, k != 1)
        hits = verify(backend, buckets, k, moduli, model, elements)
        if hits != expected or stats != archive[name]["fingerprint_candidates"]:
            raise ArithmeticError(f"{name} exact classes or comparisons differ: {hits!r}, {stats!r}")
        mixed = mixed_multiplicities(backend, moduli[source], k)
        if mixed != archive[name]["mixed_orbit_multiplicities"]:
            raise ArithmeticError("incorrect multiplicities for the mixed products")
        print(f"{name}: {PAIRS * (COLUMNS + 1):,} inputs, two repeated classes, "
              f"no reference match. Mixed multiplicities {mixed}.", flush=True)


if __name__ == "__main__":
    main()
