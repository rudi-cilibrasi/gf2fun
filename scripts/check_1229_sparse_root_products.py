"""Find sparse-root pairs whose product is a specified sparse root or generator.

The input coordinates and the NTL backend are those of
check_1229_quaternary_two_factor_search.py. Use --identities-only to verify the
reported equalities in the original field without repeating the orbit search.
"""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from check_1229_common_roots import RECORD_BYTES
from check_1229_quaternary_two_factor_search import (
    CONDUCTOR, CYCLOTOMIC, FOCUS, anchors, canonical, selected_roots, write_targets,
)
from check_degree_1229 import KNOWN, N
from check_factor_base import DATA, polynomial


def field_value(raw, row):
    if not 0 <= row < 639166:
        raise ValueError("invalid sparse coordinate index")
    raw.seek(row * RECORD_BYTES)
    bits = int.from_bytes(raw.read(RECORD_BYTES), "little")
    value, k = 0, 1
    for i in range(N):
        if (bits >> i) & 1:
            value |= (1 << k) | (1 << (CONDUCTOR - k))
        k = 2*k % CONDUCTOR
    return polynomial(value) % CYCLOTOMIC


def check_decompositions(rows, roots):
    # For t^(2^j) r_i = r_k^(2^h), take a common inverse Frobenius
    # and invert r_i. Adjacent even/odd records are reciprocal roots.
    actual = [(name, (i ^ 1, -j % N), (k, (h-j) % N))
              for name, j, i, k, h in rows]
    expected = set()

    def add(name, left, right):
        expected.add((name, left, right))
        expected.add((name, right, left))

    for taps in FOCUS:
        name = "-".join(map(str, taps))
        t = roots[name][0]
        add(name, (t, N-1), (t, N-1))
        add(name, (t, 1), (t ^ 1, 0))

    # u^7 = v^(2^284), hence u^8 = u v^(2^284).
    u_name, v_name = "166-249-332", "332-726-1089"
    u, v = roots[u_name][0], roots[v_name][0]
    add(u_name, (u, 3), (v ^ 1, 284))
    add(u_name, (u, N-3), (v, 281))
    add(v_name, (u, (3-284) % N), (u ^ 1, -284 % N))
    if len(actual) != len(expected) or set(actual) != expected:
        raise ArithmeticError("the ordered factorizations differ from the squaring and seventh-power identities")


def verify(rows, coordinates, targets):
    with coordinates.open("rb") as raw:
        for label, j, i, k, h in rows:
            if not (0 <= j < N and 0 <= h < N):
                raise ArithmeticError("invalid Frobenius index")
            t = polynomial(targets[label]) % CYCLOTOMIC
            lhs = t.pow_mod(1 << j, CYCLOTOMIC) * field_value(raw, i) % CYCLOTOMIC
            rhs = field_value(raw, k).pow_mod(1 << h, CYCLOTOMIC)
            if lhs != rhs:
                raise ArithmeticError(f"projected match does not lift at {label} {i} {k}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", type=Path)
    backends = parser.add_mutually_exclusive_group(required=True)
    backends.add_argument("--backend", type=Path, help="NTL orbit-search executable")
    backends.add_argument("--identities-only", action="store_true")
    parser.add_argument("--projected-cache", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    coordinates = args.coordinates.resolve()
    all_roots = selected_roots(coordinates)
    anchor, binary = anchors()
    targets = {"binary-generator": canonical(binary), "quartic-anchor": canonical(anchor)}
    for taps in FOCUS:
        key = "-".join(map(str, taps))
        targets[key] = all_roots[key][1]
    receipt = json.loads((DATA / "degree-1229-sparse-root-products.json").read_text())
    expected = sorted(receipt["matches"])
    if sorted(targets) != sorted(receipt["targets"]):
        raise ArithmeticError("incorrect target list")
    target_text = "".join(f"{name} {targets[name]}\n" for name in sorted(targets))
    if hashlib.sha256(target_text.encode()).hexdigest() != receipt["target_coordinates_sha256"]:
        raise ArithmeticError("the field elements differ from the scanned targets")
    if receipt["probes_per_target"] != (639166 * N):
        raise ArithmeticError("incorrect sparse catalogue size")
    check_decompositions(expected, all_roots)
    if not args.identities_only:
        exe = args.backend.resolve()
        env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            if args.projected_cache:
                packed = args.projected_cache.resolve()
                with packed.open("rb") as stream:
                    if hashlib.file_digest(stream, "sha256").hexdigest() != receipt["projected_sha256"]:
                        raise ArithmeticError("incorrect projected sparse coordinates")
            else:
                packed = root / "projected.bin"
                subprocess.run([exe, "sparse", coordinates, packed], input=f"{KNOWN}\n",
                               text=True, check=True, env=env)
            params = root / "targets.txt"
            write_targets(params, targets)
            out = subprocess.run([exe, "scan", packed, params], capture_output=True,
                                 text=True, check=True, env=env)
            found = [[name, *map(int, args)] for name, *args in map(str.split, out.stdout.splitlines())]
            if sorted(found) != expected:
                raise ArithmeticError("sparse-pair census disagrees with the recorded matches")
    verify(expected, coordinates, targets)
    print(f"Verified all {len(expected)} original-field identities for {len(targets)} targets.")


if __name__ == "__main__":
    main()
