"""Verify the global cubic pullback minimum in the degree-eleven Seroussi branch.

The default replays the attaining rows and four aggregate logarithms and orders.
--orders is compiled from check_1229_seroussi_quartic_orders.cpp. It independently
evaluates every changed norm in the original field and all individual free logs.
--frontier is the signed TSV exported by check_1229_seroussi_cubic_relation_forest.py.
--solver is the companion C++17/GMP executable. With --frontier and --real-dir
(the output directory of check_1229_seroussi_real_compact_catalogue.py) it
reconstructs both global minima. This full run uses about 5 GiB RAM and 2 GiB
temporary disk. Reference environment: CPython 3.11, NumPy, python-flint 0.9.0,
SymPy, optional NTL and GMP. All exponent computations use the full group.
"""

import argparse
import subprocess
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_cubic_relation_forest import closure, load_graph_data
from check_1229_seroussi_eleven_compact_pencils import native
from check_1229_seroussi_eleven_siblings import image, translate
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q
from check_1229_seroussi_quartic_root_incidence import FRONTIER_SHA
from check_1229_seroussi_quartic_root_lines import Pencil
from check_1229_seroussi_real_compact_catalogue import digest, norm_parameters
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of
from seroussi_cubic_pullback_graph import CubicPullbacks


def moves(receipt):
    palette = list(map(int, receipt["palette"]))
    require(all(0 < e < GROUP for e in palette), "invalid row exponent")
    pivots = {m: palette[j] for m, j in receipt["pivots"]}
    require(len(pivots) == len(receipt["pivots"]) == 7343, "duplicate cubic pivot")
    parents = np.array(sorted(pivots))
    child, represented = CubicPullbacks().children(parents)
    sibling = translate(child, 3)
    pencil = Pencil()
    require(
        np.array_equal(parents, represented)
        and np.array_equal(
            image(child, sibling, 3, pencil.table, pencil.field.inverses, pencil.sc),
            parents,
        ),
        "failed cubic factor identity",
    )
    changes = Counter()
    for p, a, b in zip(parents.tolist(), child.tolist(), sibling.tolist(), strict=True):
        changes[p] -= pivots[p]
        changes[a] += Q * pivots[p]
        changes[b] += Q * pivots[p]
    a, b, p = receipt["quartic"]
    single = np.array([a])
    require(
        translate(single, 4)[0] == b
        and image(
            single, np.array([b]), 4, pencil.table, pencil.field.inverses, pencil.sc
        )[0]
        == p,
        "failed quartic factor identity",
    )
    changes[a] += Q**2
    changes[b] += Q**2
    changes[p] -= Q
    changes = {m: e % GROUP for m, e in changes.items() if e % GROUP}
    offset = (3 * sum(pivots.values()) + 4 * Q) * pow(2, -1, GROUP) % GROUP
    return pivots, changes, offset


def selected_products(receipt, changes):
    weights = {m: receipt["old_palette"][i] for m, i in receipt["old"]}
    logs = {m: int(e) for m, e in receipt["known"]}
    require(
        weights.keys() <= changes.keys()
        and logs.keys() <= changes.keys()
        and not (weights.keys() & logs.keys()),
        "inconsistent signed/free inputs",
    )
    new = {m: (weights.get(m, 0) + e) % GROUP for m, e in changes.items()}
    absorbed = {m: new[m] for m in logs}
    require(len(logs) == 353 and all(absorbed.values()), "free cubic support")
    for degree, counts in [(3, (10592, 5362)), (4, (2, 1))]:
        old = {m for m in weights if m >> (10 * degree) == 1}
        after = {
            m for m, e in new.items() if e and m not in logs and m >> (10 * degree) == 1
        }
        require((len(old - after), len(after - old)) == counts, "wrong support change")
    return weights, logs, absorbed


def block_product(zs, powers, field):
    """Group equal exponents before evaluating their aggregate."""
    products = {}
    for z, e in zip(zs, powers, strict=True):
        if e:
            products[e] = z if e not in products else products[e] * z % field
    out = polynomial(1)
    for e, z in products.items():
        out = out * z.pow_mod(e, field) % field
    return out


def coordinates(raw):
    return (
        polynomial(int.from_bytes(raw[i : i + 160], "little"))
        for i in range(0, len(raw), 160)
    )


def field_checks(receipt, changes, offset, logs, absorbed, backend, work):
    field, base = binary_field()
    inv_x = base.pow_mod(-pow(2, -1, GROUP) % GROUP, field)
    names = sorted(logs)
    raw = b64decode(receipt["known_coords"])
    require(
        len(raw) == 160 * len(names)
        and sha256(raw).hexdigest() == receipt["known_coords_sha256"],
        "cubic norm coordinates",
    )
    if backend:
        masks, out, flags, exps = (
            work / name for name in ["known", "coords", "flags", "logs"]
        )
        masks.write_bytes(b"".join(m.to_bytes(8, "little") for m in names))
        exps.write_bytes(
            b"".join(e.to_bytes(118, "little") for e in [1, *[logs[m] for m in names]])
        )
        native(backend, ["--degree", "3", masks, out, flags, exps], norm_parameters())
        expected = (v * inv_x % field for v in coordinates(raw))
        require(
            all(
                x == y
                for x, y in zip(coordinates(out.read_bytes()), expected, strict=True)
            ),
            "original cubic norm coordinates",
        )
        require(
            len(flags.read_bytes()) == len(names) + 1
            and not any(flags.read_bytes())
            and all(gcd(e, COFACTOR) == 1 for e in logs.values()),
            "individual cubic orders",
        )
    delta = (
        base.pow_mod(offset, field)
        * block_product(
            (v * inv_x % field for v in coordinates(raw)),
            [absorbed[m] for m in names],
            field,
        )
        % field
    )
    exponent = (offset + sum(absorbed[m] * logs[m] for m in names)) % COFACTOR
    if backend:
        names = sorted(changes)
        masks, out, flags = (work / name for name in ["touched", "all", "all-flags"])
        masks.write_bytes(
            b"".join((m << 10 if m < Q**4 else m).to_bytes(8, "little") for m in names)
        )
        native(backend, ["--degree", "4", masks, out, flags], norm_parameters())
        raw = out.read_bytes()
        require(
            len(raw) == 160 * len(names)
            and sha256(raw).hexdigest() == receipt["all_coords_sha256"],
            "original-field norms of the full move",
        )
        powers = [(absorbed.get(m, 0) - changes[m]) % GROUP for m in names]
        pad = sum(e for m, e in zip(names, powers) if m < Q**4)
        require(
            block_product(coordinates(raw), powers, field)
            * inv_x.pow_mod(pad % GROUP, field)
            % field
            == delta,
            "full signed norm product differs",
        )
    prior = read_data("seroussi-quartic-sibling-logs.json.gz")["branch"]
    outputs = {"increment": (delta, exponent)}
    for key, sign in [("degree11", 1), ("degree44", -1), ("whole", -1)]:
        z, old, _ = prior[key]
        outputs[key] = (
            polynomial(int(z, 16)) * delta.pow_mod(sign % GROUP, field) % field,
            (int(old) + sign * exponent) % COFACTOR,
        )
    for key, (z, e) in outputs.items():
        fail = [p for p in PRIMES if z.pow_mod(GROUP // p, field).is_one()]
        require(
            z.pow_mod(KNOWN, field) == base.pow_mod(KNOWN * e, field)
            and receipt["multipliers"][key]
            == [hex(mask_of(z)), str(e), str(gcd(e, COFACTOR)), list(map(str, fail))],
            key + " order/log",
        )
    (model,) = (m for m in read_data("frobenius-models.json") if m["q"] == Q)
    root = polynomial(int(model["sparse_root_hex"]["seroussi"], 16)).pow_mod(
        10 << 693, field
    )
    residual = root * outputs["whole"][0].xgcd(field)[1] % field
    require(
        [p for p in PRIMES if residual.pow_mod(GROUP // p, field).is_one()]
        == receipt["residual_failed_primes"],
        "whole sparse-root residual order components",
    )


def original_frontier(path, work, weights, touched):
    require(digest(path) == FRONTIER_SHA, "signed frontier SHA-256")
    observed = {}
    count = 0
    quartics = 0
    # Stream to fixed-width blocks so the 22-million-line TSV need not reside in RAM.
    with (
        path.open() as inp,
        (work / "initial.bin").open("wb") as masks,
        (work / "weights.bin").open("wb") as ws,
    ):
        words, exps = [], []
        for line in inp:
            m, e = map(int, line.split())
            if m in touched:
                observed[m] = e
            if m >> 30 == 1:
                words.append(m - Q**3)
                exps.append(e)
                count += 1
                if len(words) == 65536:
                    masks.write(np.array(words, dtype="<u4").tobytes())
                    ws.write(np.array(exps, dtype="<i8").tobytes())
                    words.clear()
                    exps.clear()
            else:
                require(m >> 40 == 1, "unexpected signed irreducible degree")
                quartics += 1
        masks.write(np.array(words, dtype="<u4").tobytes())
        ws.write(np.array(exps, dtype="<i8").tobytes())
    prior = read_data("seroussi-quartic-sibling-logs.json.gz")["branch"]["places"]
    require(
        not any(m in touched for m in prior)
        and observed == weights
        and (count, quartics) == (12566422, 9707505),
        "original signed coefficients",
    )


def check_residues(record):
    for words in record["full_states"]:
        labels = list(map(int, words))
        require(
            len(labels) == len(set(labels)) == 399
            and 0 in labels
            and all(0 <= v < GROUP for v in labels),
            "full-group state labels",
        )
        d = 1
        for x, y in combinations(labels, 2):
            d = d * (x - y) % GROUP
        require(gcd(d, GROUP) == 36871, "state discriminant")


def global_minima(solver, real_dir, work, pivots, expected_logs, state_lists):
    solver = solver.resolve()
    hashes = read_data("seroussi-real-compact-catalogue.json")["exports_sha256"]
    for name in ["singles.npy", "pairs.npy", "target.logs"]:
        require(
            digest(real_dir / name) == hashes[name], "incorrect real catalogue input"
        )
    initial = work / "initial.bin"
    known, trace, primary, edges, _, pairs = load_graph_data(real_dir)
    closure(CubicPullbacks(), known, trace, primary, edges, pairs)
    require(
        len(known) == 585108 and all(known[m] == e for m, e in expected_logs.items()),
        "calibrated cubic bank",
    )
    for calibrated, expected in [
        (False, (84715752, 12561309, 6764)),
        (True, (86439699, 12561192, 7343)),
    ]:
        if calibrated:
            ordered = np.array(sorted(known), dtype="<u4") - Q**3
            require(
                not np.intersect1d(np.fromfile(initial, dtype="<u4"), ordered).size,
                "initial support contains a free cubic",
            )
            with initial.open("ab") as out:
                ordered.tofile(out)
            np.arange(12566422, 12566422 + len(known), dtype="<u4").tofile(
                work / "known-id.bin"
            )
        subprocess.run([solver, "--graph", initial, work], check=True)
        args = [solver, "--solve", work] + (["--calibrated"] if calibrated else [])
        out = subprocess.check_output(args, text=True)
        fields = out.split()
        stats = dict(zip(fields[::2], fields[1::2]))
        require(
            tuple(int(stats[k]) for k in ["points", "minimum", "pivots"]) == expected,
            "global optimum changed",
        )
        cycles = sorted(
            int(line.split()[0])
            for line in (work / "cycle.tsv").read_text().splitlines()
        )
        require(cycles == [6, 10, 67, 309, 404, 693, 16940], "cycle census")
        if calibrated:
            reproduced = dict(
                tuple(map(int, line.split()))
                for line in (work / "global-pivots.tsv").read_text().splitlines()
            )
            require(pivots == reproduced, "attaining cubic pivots")
        states = (work / "states.txt").read_text().splitlines()
        require(
            states == state_lists[int(calibrated)]
            and stats["discriminant-gcd"] == "36871",
            "incorrect state separation",
        )
        print(out.strip(), flush=True)
        # The sole divisor where distinct full-group states coalesce.
        small = subprocess.check_output([*args, "--small-prime"], text=True)
        fields = small.split()
        summary = dict(zip(fields[::2], fields[1::2]))
        require(
            int(summary["minimum"]) == expected[1] and int(summary["states"]) == 398,
            "exceptional prime minimum",
        )
        print(small.strip(), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orders", type=Path)
    p.add_argument("--frontier", type=Path)
    p.add_argument("--solver", type=Path)
    p.add_argument("--real-dir", type=Path)
    args = p.parse_args()
    if args.solver and (not args.frontier or not args.real_dir):
        p.error("--solver requires --frontier and --real-dir")
    rec = read_data("seroussi-cubic-fibre-minimum.json.gz")
    check_residues(rec)
    pivots, changes, offset = moves(rec)
    weights, logs, absorbed = selected_products(rec, changes)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.frontier:
            original_frontier(args.frontier, work, weights, changes)
        if args.solver:
            global_minima(
                args.solver, args.real_dir, work, pivots, logs, rec["full_states"]
            )
        field_checks(rec, changes, offset, logs, absorbed, args.orders, work)
    print("Verified 7,343 cubic rows, 353 calibrated terms, and one quartic move.")
    print(
        "Final signed support: 12,561,192 uncalibrated cubics and 9,707,503 quartics."
    )


if __name__ == "__main__":
    main()
