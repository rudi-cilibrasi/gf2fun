"""Check the calibrated cubic factors in short signed powers of two sparse roots.

Build check_1229_height_two_norm_bank.cpp with C++17, -O3 -lntl -lgmp
and pass its executable as the positional argument. The optional full census
requires check_1229_height_two_sparse_pencils.cpp built the same way and the
work directory exported by check_1229_seroussi_real_compact_catalogue.py.
Use CPython 3.11, python-flint 0.9.0, NumPy and SymPy.
"""
import argparse
from hashlib import file_digest, sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from struct import pack
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_height_two_trace_line_descent import CubicConstants, census as trace_census
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_cubic_relation_forest import closure, load_graph_data
from check_1229_seroussi_degree_ten import native_checks
from check_1229_seroussi_eleven_siblings import translate
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, binary_polynomial, packed, read_model, unpack
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_quartic_root_incidence import QuarticGeometry
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_sextic_subline import check as ordinary_halving
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from census_1229_seroussi_eleven_compact_pencils import search
from period_coordinate import mask_of
from seroussi_cubic_pullback_graph import CubicPullbacks

POWERS = (-7, -5, -3, -1, 3, 5, 7)
TAPS = {"product": (27, 50, 77), "seroussi": (2, 6, 15)}
SEXTIC = 0x19631BA8543BB77E


def key(row):
    return row["root"], row["e"], row["j"], int(row["cubic"], 16)


def verify_equations(record, model, field, scalars, backend):
    ring = field.context()
    binary, _ = binary_field()
    common, = [f for f in read_data("frobenius-models.json") if f["q"] == Q]
    absolute = polynomial(int(model["binary_modulus_hex"], 16))
    generator = polynomial(int(model["certified_generator_hex"], 16))
    norms = {int(m, 16): (int(v["coordinate"], 16), int(v["log"]))
             for m, v in record["norms"].items()}
    require(all(v["index"] == 1 for v in record["norms"].values()) and
            all(0 <= e < COFACTOR and gcd(e, COFACTOR) == 1 for _, e in norms.values()),
            "invalid individual order certificate")
    native_checks(backend, model, norms)
    used = set()
    hits = {key(row) for row in record["rows"]}
    require(len(record["rows"]) == len(hits) == 11, "missing or duplicate incidence")

    for name, taps in TAPS.items():
        rb = polynomial(int(common["sparse_root_hex"][name], 16))
        source = int(model["sparse_root_hex"][name], 16)
        root = binary_polynomial(source, ring) % field
        sparse = sum(1 << i for i in (0, *taps, 1229))
        require(rb.compose_mod(generator, absolute) == polynomial(source) and
                polynomial(sparse).compose_mod(rb, binary).is_zero() and
                binary_polynomial(sparse, ring).compose_mod(root, field).is_zero(),
                "incorrect sparse root or embedding")
        require(all(not rb.pow_mod(GROUP // p, binary).is_one() for p in PRIMES),
                "sparse root failed a known prime")
        offsets = [0]
        rows = [row for row in record["rows"] if row["root"] == name]
        require(len(rows) == (5 if name == "product" else 6), "incorrect root counts")
        for row in rows:
            _, e, j, cubic = key(row)
            require(e in POWERS and 0 <= j < 1229, "incorrect signed exponent")
            # Power in H and embed the result before canonical reduction over B.
            # The sparse-root checks above fix this isomorphism, including its Frobenius orientation.
            power = rb.pow_mod((e << j) % GROUP, binary).compose_mod(generator, absolute)
            A = (binary_polynomial(mask_of(power), ring) % field).monic()
            B, J = ring.one(), ring.one()
            degree_by_mask = {}
            klog = 0
            for side in ("known", "high"):
                for d, weight, mask_hex in row[side]:
                    m = int(mask_hex, 16)
                    P = unpack(m, ring, scalars)
                    require(weight > 0 and m not in degree_by_mask and
                            P.is_monic() and P.degree() == d and P.is_irreducible(),
                            "invalid place or multiplicity")
                    degree_by_mask[m] = d
                    if side == "known":
                        require(d <= 2 or (d == 3 and m == cubic), "unexpected known place")
                        used.add(m)
                        B *= P**weight
                        klog += weight * norms[m][1]
                    else:
                        require(d >= 3, "unabsorbed scalar factor")
                        J *= P**weight
            bm = packed(B)
            require(B * J == A and [d for d, _, m in row["known"] if int(m, 16) == cubic] == [3]
                    and bm == int(row["aggregate"], 16) and
                    int(row["log"]) == norms[bm][1] == klog % COFACTOR,
                    "incorrect literal factorization or multiplier")
            used.add(bm)
            if name == "product" and (e, j) in ((-1, 901), (-1, 1068)):
                expected = [6, 1217] if j == 901 else [448, 775]
                require(sorted(d for d, n, _ in row["high"] for _ in range(n)) == expected and
                        (j != 901 or SEXTIC in degree_by_mask), "incorrect two-place equation")
            # Normalize each residual product to a common power of its sparse root.
            undo = pow(10 * (e << j), -1, GROUP)
            kappa = polynomial(norms[bm][0]).pow_mod(undo, binary)
            residual = rb * kappa.xgcd(binary)[1] % binary
            require(all(not residual.pow_mod(GROUP // p, binary).is_one() for p in PRIMES),
                    "residual missing a known prime")
            offsets.append(klog * undo % COFACTOR)
        require(all(gcd(a - b, COFACTOR) == 1 for a, b in combinations(offsets, 2)),
                "normalized offsets collide at a cofactor prime")
    require(used == set(norms) and len(norms) == 47, "incorrect set of norms")
    print("11 complete factorizations and 47 primitive norms. Both normalized index products divide C.",
          flush=True)


def verify_cubic_families(record, ring, scalars):
    other = []
    for row in record["rows"]:
        m = int(row["cubic"], 16)
        P = unpack(m, ring, scalars)
        c = P[2] + 1
        a = (P[1] + scalars[246] + c) / scalars[6]
        if P[0] != scalars[6] + c * scalars[246] or a*c == 1:
            other.append(m)
    require(len(other) == 2, "unexpected scalar-circle count")
    table, inv, _ = base_tables(scalars)
    results = search(np.asarray(other, dtype=np.int64), np.ones(2, dtype=np.int64),
                     3, ring, scalars, table.astype(np.uint16), inv, circle_basis(ring, scalars)[2:])
    require(sorted(r[0] for r in results) == sorted(other) and
            all([(m, e) for m, e in factors if m >= 1 << 30] == [(target, 1)]
                for target, _, _, factors in results), "quadratic pencil did not isolate both cubics")


def verify_two_place_components(record, model, backend):
    binary, anchor = binary_field()
    components = record["two_place_components"]
    require(set(components) == {"6", "1217", "448", "775"}, "incorrect residual degrees")
    # The native norm checker can verify any specified component. Its four
    # independent prime-index tests also apply to these partially known norms.
    small = PRIMES[0]
    data = [[int(model["binary_modulus_hex"], 16), mask_of(binary),
             int(model["constant_generator_hex"], 16), int(model["certified_generator_hex"], 16),
             mask_of(anchor), small, *PRIMES, 4]]
    for row in record["rows"]:
        if (row["root"], row["e"], row["j"]) not in (("product", -1, 901), ("product", -1, 1068)):
            continue
        for degree, weight, mask in row["high"]:
            info = components[str(degree)]
            coord = int(info["coordinate"], 16)
            value = polynomial(coord)
            require(weight == 1 and len(info["small_logs"]) == 2 and
                    not value.pow_mod(KNOWN, binary).is_one(), "trivial cofactor projection")
            for p, ell in zip(PRIMES[:2], info["small_logs"], strict=True):
                require(0 < ell < p and value.pow_mod(GROUP // p, binary) ==
                        anchor.pow_mod(ell * (GROUP // p), binary), "incorrect small logarithm")
            data.append([int(mask, 16), coord, info["small_logs"][0]])
    require(len(data) == 5, "missing two-place components")
    subprocess.run([backend.resolve()], text=True, check=True,
                   input="".join(" ".join(map(str, row)) + "\n" for row in data))
    print("Four residual norms pass every known prime and have nontrivial cofactor projections.",
          flush=True)


def verify_census(record, model, backend, work):
    pins = read_data("seroussi-cubic-relation-forest.json")["catalogue_sha256"]
    for name, digest in pins.items():
        with (work / name).open("rb") as stream:
            require(file_digest(stream, "sha256").hexdigest() == digest, "incorrect real catalogue")
    known, trace, primary, edges, _, pairs = load_graph_data(work)
    closure(CubicPullbacks(), known, trace, primary, edges, pairs)
    require(len(known) == 585108, "wrong closed cubic catalogue")
    absolute = polynomial(int(model["binary_modulus_hex"], 16))
    modulus = int(model["relative_modulus_packed_hex"], 16)
    found = set()
    count = 0
    for name in TAPS:
        root = polynomial(int(model["sparse_root_hex"][name], 16))
        for e in POWERS:
            base = root if e > 0 else root.xgcd(absolute)[1]
            seed = mask_of(base.pow_mod(abs(e), absolute))
            process = subprocess.run([backend.resolve(), "census"], input=f"{modulus} {seed}\n",
                                     capture_output=True, text=True, check=True)
            cubics = []
            for line in process.stdout.splitlines():
                j, *coeffs = map(int, line.split())
                require(len(coeffs) in (4, 5) and coeffs[-1] == 1 and
                        all(0 <= c < Q for c in coeffs) and 0 <= j < 1229, "invalid census row")
                if len(coeffs) == 4:
                    m = sum(c << (10 * k) for k, c in enumerate(coeffs))
                    cubics.append((j, m))
                    if m in known:
                        require(known[m] == int(record["norms"][hex(m)]["log"]),
                                "literal cubic disagrees with catalogue")
                        found.add((name, e, j, m))
            require(len(cubics) == len(set(cubics)), "repeated cubic in one representative")
            digest = sha256(b"".join(pack("<II", *v) for v in sorted(cubics))).hexdigest()
            require([len(cubics), digest] == record["census"][name][str(e)], "cubic census differs")
            count += len(cubics)
            print(f"{name} {e:+d}  {len(cubics)} cubic occurrences", flush=True)
    require(count == 5732 and found == {key(row) for row in record["rows"]},
            "incomplete bounded search")
    print("5,732 occurrences checked against 585,108 calibrated cubics, with 11 hits.")


def verify_sextic():
    geo = QuarticGeometry()
    s, ring = geo.sc, geo.ring
    x = ring.gen()
    h, u = x*x + x + s[246], s[6]
    P = unpack(SEXTIC, ring, s)
    require(P.is_irreducible() and P.degree() == 6, "incorrect sextic")
    table, inv, _ = base_tables(s)
    masks = np.array([SEXTIC], dtype=np.int64)
    # Scalar chart f/g = X and the original calibrated quadratic pencil f/g.
    for basis in ((u*x, h*x+u, h*x, h), circle_basis(ring, s)[2:]):
        require(not search(masks, np.ones(1, dtype=np.int64), 6, ring, s,
                           table.astype(np.uint16), inv, basis), "sextic circle incidence")
    _, sextics = trace_census(CubicConstants())
    require((SEXTIC ^ (1 << 60)) not in sextics and geo.lookup(SEXTIC) is None,
            "Hilbert-90 or quartic-root subline incidence")
    y = (x + u*h.inverse_mod(P)) % P
    require((y.pow_mod(Q, P) + y) != 1 and translate(masks, 6)[0] != SEXTIC,
            "translation subline or fixed pullback")
    ordinary_halving(P, SEXTIC)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("norm_backend", type=Path)
    parser.add_argument("--census", type=Path, metavar="SPARSE_PENCIL_BACKEND")
    parser.add_argument("--real-dir", type=Path, metavar="DIR")
    parser.add_argument("--sextic", action="store_true")
    args = parser.parse_args()
    if bool(args.census) != bool(args.real_dir):
        parser.error("--census and --real-dir are used together")
    record = read_data("signed-power-cubic-factors.json.gz")
    model, field, scalars, _, _ = read_model()
    verify_equations(record, model, field, scalars, args.norm_backend)
    verify_cubic_families(record, field.context(), scalars)
    verify_two_place_components(record, model, args.norm_backend)
    if args.sextic:
        verify_sextic()
    if args.census:
        verify_census(record, model, args.census, args.real_dir)


if __name__ == "__main__":
    main()
