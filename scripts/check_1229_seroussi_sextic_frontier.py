"""Recover signed compact multipliers for every quadratic-source pencil through the j=275 sextic.

The scalar coordinates are the --coordinates bank of check_1229_height_two_norm_pairs.cpp
in cubic-census order. If absent, --generator creates them. The remaining native
backends are check_1229_seroussi_quartic_orders.cpp, check_1229_seroussi_compact_orders.cpp
and check_1229_seroussi_signed_norm_products.cpp. The --norm-backend is
check_1229_height_two_norm_bank.cpp. Build each in scripts/ with
g++ -std=c++17 -O3 -fopenmp SCRIPT.cpp -lntl -lgmp -o BACKEND.
Use CPython 3.11 with NumPy, SymPy and python-flint 0.9.0. Supply a
scratch directory with --work. The optional --real-singles input is
singles.npy from check_1229_seroussi_real_compact_catalogue.py.
"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path

import numpy as np

from census_1229_seroussi_eleven_compact_pencils import search
from check_1229_height_two_norm_pairs import require, labels, model_parameters
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K, T, bits
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_eleven_circle_logs import (
    direct,
    logarithms,
    search as ordinary,
)
from check_1229_seroussi_eleven_compact_pencils import native, packed
from check_1229_seroussi_fifteen_compact_pencils import slope_factors
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, read_model, packed as place_mask
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_sextic_primary_rows import Sources
from check_1229_seroussi_sextic_quartics import circle
from check_degree_1229 import COFACTOR as C, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of
from recover_1229_seroussi_quartic_logs import decode_archive

NAME = "seroussi-sextic-frontier.json.gz"


def with_bank(src, quadrics, ext, sc):
    ring = ext.context()
    tab, inv, _ = base_tables(sc)
    tab = tab.astype(np.uint16)
    basis = circle_basis(ring, sc)[2:]
    masks = np.asarray(sorted(quadrics), dtype=np.uint64)
    scalar = []
    for i in range(0, len(masks), 128000):
        chunk = masks[i : i + 128000]
        batch = np.zeros(len(chunk), dtype=[("mask", "<u8"), ("weight", "<i8")])
        batch["mask"] = chunk
        batch["weight"] = 1
        scalar.extend(ordinary(batch, ring, sc, tab, inv))
    keys = {m for m, *_ in scalar}
    exps = dict(zip((m for m, *_ in scalar), logarithms(scalar), strict=True))
    require(
        len(keys) == len(exps) == 505, "ordinary scalar/fixed quartic cutoff changed"
    )
    masks = masks[~np.isin(masks, sorted(keys))]
    primary = np.frombuffer(
        gzip.decompress(
            (DATA / "degree-1229-seroussi-all-quartic-masks.bin.gz").read_bytes()
        ),
        dtype="<u8",
    )
    vector = decode_archive(
        DATA / "degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz",
        b"SCFA",
        len(primary),
    )
    ids = np.flatnonzero(np.isin(primary, masks))
    require(len(ids) == 1, "wrong direct pencil overlap")
    direct_mask = int(primary[ids[0]])
    exps[direct_mask] = vector[ids[0]]
    rows = []
    for i in range(0, len(masks), 128000):
        chunk = masks[i : i + 128000]
        rows.extend(
            search(chunk, np.ones(len(chunk), dtype=int), 4, ring, sc, tab, inv, basis)
        )
    good = []
    targets = set(quadrics)
    external = Counter()
    for m, _, par, fs in rows:
        require(
            sum(1 for v, e in fs if v in targets) == 1,
            "secondary compact has multiple primary factors",
        )
        require(all(gcd(e, C) == 1 for _, e in fs), "nonunit secondary multiplicity")
        external.update(v for v, e in fs if v not in targets and v.bit_length() > 21)
        if all(v == m or v.bit_length() <= 21 for v, e in fs):
            require(
                all(e == 1 for v, e in fs if v == m), "unexpected compact multiplicity"
            )
            good.append((m, par))
    require(
        len(rows) == 463
        and len(good) == 18
        and len(external) == 498
        and set(external.values()) == {1},
        "incomplete secondary compact or private external census",
    )
    s = src.field
    first, second, col = slope_factors(s, src.real, src.restrict, src.scalar, primary)
    logs = cofactor_exponents(BASE_LOGS)
    _, g, A, H, D, V = circle_basis(K, src.embed)
    inf = sum(e * logs[src.scalar[bits(z)]] for z, e in g.roots())
    for m, (a, t, r, c) in good:
        aa, tau, rho, cc = (src.embed[i] for i in (a, t, r, c))
        b = min((z for z, _ in (T * T + tau * T + rho).roots()), key=bits)
        J = aa * A + b * H + tau * D + cc * V
        P = K([src.embed[(m >> (10 * i)) % Q] for i in range(5)])
        p = J.gcd(P).monic()
        rem = J // p
        require(
            t
            and p.degree() == 2
            and src.coefficient_norm(p) == m
            and sum(e for z, e in rem.roots()) == rem.degree(),
            "incorrect secondary quadratic norm",
        )
        pts = circle(s, src.real, bits(aa), bits(b), bits(cc))
        indices = np.concatenate((first[pts], second[pts]))
        cols = col[pts][col[pts] >= 0]
        require(len(cols) == np.unique(cols).size, "double-counted a nonreal source")
        e0 = sum(logs[i] for i in indices[indices >= 0]) + (inf if a == 0 else 0) - 2
        e0 -= Q * sum(e * logs[src.scalar[bits(z)]] for z, e in rem.roots())
        exps[m] = (e0 + sum(vector[j] for j in cols)) * pow(Q, -1, C) % C
    return exps, [(m, par) for m, par in sorted(good)], direct_mask, set(external)


def run(args):
    work = args.work
    work.mkdir(parents=True, exist_ok=True)
    src = Sources()
    rows = src.equations()
    quartics = [m for _, _, qs, _ in rows for m in qs]
    require(
        len(rows) == 990
        and len(quartics) == len(set(quartics)) == 507657
        and sum(len(hr) for _, _, _, hr in rows) == 308,
        "incorrect primary plane or private supports",
    )
    coefficients = {e for _, _, qs, _ in rows for e in qs.values()}
    require(
        all(gcd(e, C) == 1 for e in coefficients), "nonunit primary quartic coefficient"
    )
    model, ext, sc, _, _ = read_model()
    logs, good, direct_mask, outside = with_bank(src, quartics, ext, sc)
    require(
        not any(outside.intersection(other) for _, _, _, other in rows),
        "a secondary factor is a primary sextic",
    )
    if args.real_singles:
        cert = read_data("seroussi-real-compact-catalogue.json")
        require(
            sha256(args.real_singles.read_bytes()).hexdigest()
            == cert["exports_sha256"]["singles.npy"],
            "incorrect complete real compact catalogue",
        )
        global_masks = np.load(args.real_singles)[:, 0]
        # Larger external masks automatically lie outside the uint64 catalogue.
        small_external = [m for m in outside if m.bit_length() <= 64]
        all_places = np.asarray(
            quartics + [m for _, _, _, more in rows for m in more] + small_external,
            dtype="<u8",
        )
        require(
            np.intersect1d(global_masks, all_places).size == 0,
            "an external or primary place is already real-calibrated",
        )
        print(
            "The complete real catalogue is disjoint from the primary quartics, auxiliary sextics and private external factors."
        )
    keys = sorted(logs)
    raw = packed((logs[m] for m in keys), 118)
    group_coords, flags = direct(args.quartic_backend, [[m, 1] for m in keys], raw)
    indices = Counter(
        gcd(logs[m], C) * prod(p for i, p in enumerate(PRIMES) if flag >> i & 1)
        for m, flag in zip(keys, flags, strict=True)
    )
    print(
        "524 original quartic logs and their group indices:", dict(indices), flush=True
    )
    binary, base = binary_field()
    scalar_path = args.scalar_coordinates or work / "scalar.coords"
    if not scalar_path.exists() and args.generator:
        path = work / "scalar.labels"
        path.write_bytes(labels())
        (common,) = [r for r in read_data("frobenius-models.json") if r["q"] == Q]
        native(
            args.generator,
            ["--coordinates", path, scalar_path],
            model_parameters(common, (6, 246)),
        )
    basecoords = scalar_path.read_bytes()
    require(
        sha256(basecoords).hexdigest()
        == read_data("height-two-cubic-census.json")["coordinates_sha256"],
        "incorrect cubic-census scalar bank",
    )
    scalar_logs = cofactor_exponents(BASE_LOGS)
    weight = list(scalar_logs) + [logs[m] for m in keys]
    index = {m: len(scalar_logs) + i for i, m in enumerate(keys)}
    col = []
    exp = []
    ptr = [0]
    es = []
    incomplete = []
    left = []
    for coeffs, indices0, q, h in rows:
        idx = dict(indices0)
        for m, w in q.items():
            if m in index:
                idx[index[m]] = w
        es.append(sum(weight[j] * w for j, w in idx.items()) % C)
        col.extend(idx)
        exp.extend(idx.values())
        ptr.append(len(col))
        incomplete.append(len(q.keys() - index.keys()))
        left.append(dict(h) | {m: e for m, e in q.items() if m not in index})
    require(
        sorted(incomplete)[:3] == [480, 480, 481] and all(len(x) >= 480 for x in left),
        "incorrect private quartic minimum",
    )
    (work / "bank").write_bytes(basecoords + group_coords)
    for name, items, typ in [
        ("index", col, "<u4"),
        ("ptr", ptr, "<u4"),
        ("multiplicity", exp, "<i4"),
    ]:
        np.asarray(items, dtype=typ).tofile(work / name)
    native(
        args.product_backend,
        [work / s for s in ("bank", "ptr", "index", "multiplicity", "multipliers")],
        [mask_of(binary)],
    )
    coords = (work / "multipliers").read_bytes()
    require(
        len(coords) == 160 * len(es), "incorrect number of evaluated source products"
    )
    anchor = packed([mask_of(base)], 160)
    params = [mask_of(binary), KNOWN, *PRIMES]
    (work / "values").write_bytes(anchor + coords)
    (work / "logs").write_bytes(packed([1, *es], 118))
    native(
        args.order_backend,
        ["powers", work / "values", work / "known.flags", work / "logs"],
        params,
    )
    Kflags = (work / "known.flags").read_bytes()[1:]
    row = read_data("seroussi-sextic-pencils.json")["sextic"]
    target = polynomial(int(row["target_coordinate"], 16)).pow_mod(Q, binary)
    values = [
        polynomial(int.from_bytes(coords[i : i + 160], "little"))
        for i in range(0, len(coords), 160)
    ]
    residual = [target * z.xgcd(binary)[1] % binary for z in values]
    (work / "residuals").write_bytes(
        anchor + packed([mask_of(target), *(mask_of(z) for z in residual)], 160)
    )
    native(
        args.order_backend,
        ["powers", work / "residuals", work / "residual.flags"],
        params,
    )
    Rflags = (work / "residual.flags").read_bytes()[1:]
    disc = 1
    for i, z in enumerate(es):
        delta = z
        for y in es[:i]:
            delta = delta * (z - y) % C
        disc = disc * delta % C
    require(gcd(disc, C) == 1, "a primary scalar offset or difference is not a unit")
    best = [i for i in range(len(rows)) if len(left[i]) == 480]
    require(len(best) == 2, "incorrect number of minimum rows")
    known_orders = [
        gcd(e, C) * prod(p for i, p in enumerate(PRIMES) if flag >> i & 1)
        for e, flag in zip(es, Kflags, strict=True)
    ]
    for i in best:
        signed = {m: -w for m, w in left[i].items()}
        signed[int(row["target_mask"], 16)] = Q
        P = signed_product(signed, ext, sc)
        native_checks(
            args.norm_backend, model, {place_mask(P): (mask_of(values[i]), es[i])}
        )
    i, j = best
    ratio = values[i] * values[j].xgcd(binary)[1] % binary
    re = (es[i] - es[j]) % C
    require(
        ratio.pow_mod(KNOWN, binary) == base.pow_mod(KNOWN * re, binary),
        "incorrect minimum-row quotient",
    )
    order = gcd(re, C) * prod(
        p for p in PRIMES if ratio.pow_mod(GROUP // p, binary) == 1
    )
    result = {
        "quartics": [[m, str(logs[m])] for m in keys],
        "exceptional_quartics": [
            [m, int(f)] for m, f in zip(keys, flags, strict=True) if f
        ],
        "offsets": [[r[0], str(e)] for r, e in zip(rows, es, strict=True)],
        "compact": good,
        "direct": direct_mask,
        "multipliers_sha256": sha256(coords).hexdigest(),
        "logs_sha256": sha256(packed(es, 118)).hexdigest(),
        "cofactor_discriminant": str(disc),
        "known_index_counts": [
            [str(k), v] for k, v in sorted(Counter(known_orders).items())
        ],
        "quartic_index_counts": [[str(k), v] for k, v in sorted(indices.items())],
        "target_prime_mask": Rflags[0],
        "residual_prime_mask": [[i, v] for i, v in enumerate(Rflags[1:]) if v],
        "minima": [[rows[i][0], str(es[i]), hex(mask_of(values[i]))] for i in best],
        "minimum_ratio_index": str(order),
        "minimum_ratio_log": str(re),
    }
    result = json.loads(json.dumps(result))
    print(
        "Minimum private quartic support 480 in two rows; quotient index",
        order,
        flush=True,
    )
    print(
        "Known multiplier indices",
        Counter(known_orders),
        "target prime mask",
        Rflags[0],
        "residual primaries",
        Counter(Rflags[1:]),
        flush=True,
    )
    if args.output:
        args.output.write_bytes(
            gzip.compress(json.dumps(result, separators=(",", ":")).encode(), mtime=0)
        )
    else:
        require(result == read_data(NAME), "the numerical primary receipt differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (
        "work",
        "quartic-backend",
        "order-backend",
        "product-backend",
        "norm-backend",
    ):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument(
        "--generator",
        type=Path,
        help="optional backend check_1229_height_two_norm_pairs.cpp",
    )
    parser.add_argument("--scalar-coordinates", type=Path)
    parser.add_argument(
        "--real-singles",
        type=Path,
        help="singles.npy exported by the real compact catalogue verifier",
    )
    parser.add_argument("--output", type=Path)
    run(parser.parse_args())
