"""Verify the 2,016 whole-root equations with r^(10*2^928) on the left.

Use CPython 3.11, python-flint 0.9.0, NumPy and SymPy. First run
check_1229_seroussi_sextic_frontier.py. Pass its generated multipliers file
with --prior-multipliers and its scalar coordinate input with
--scalar-coordinates. The four backends have the same names there. Build
the --quartic-backend from the published check_1229_seroussi_quartic_orders.cpp
which supports --degree 6. Working files occupy about 90 MB.
"""

import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path

import numpy as np

from check_1229_height_two_norm_pairs import require, labels, model_parameters
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_seroussi_complement import frobenius
from check_1229_hermitian_descent import K, bits
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_eleven_circle_logs import direct, search as scalar_circles
from census_1229_seroussi_eleven_compact_pencils import search as compact_circles
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_eleven_compact_pencils import native, packed
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import (
    Q,
    binary_polynomial,
    packed as place_mask,
    read_model,
    unpack,
)
from check_1229_seroussi_sextic_primary_rows import Sources
from check_degree_1229 import COFACTOR as C, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of

NAME = "seroussi-twin-sextics.json.gz"


def decode_coordinates(raw):
    require(len(raw) % 160 == 0, "incomplete field coordinate")
    return [
        polynomial(int.from_bytes(raw[i : i + 160], "little"))
        for i in range(0, len(raw), 160)
    ]


def check_powers(args, values, exponents, modulus, anchor):
    """Check every known prime, and optionally each supplied cofactor exponent."""
    work = args.work
    (work / "powers.in").write_bytes(
        packed([mask_of(anchor), *(mask_of(z) for z in values)], 160)
    )
    command = ["powers", work / "powers.in", work / "powers.flags"]
    if exponents is not None:
        require(
            len(values) == len(exponents) and all(gcd(e, C) == 1 for e in exponents),
            "invalid multiplier exponents",
        )
        (work / "powers.logs").write_bytes(packed([1, *exponents], 118))
        command.append(work / "powers.logs")
    native(args.order_backend, command, [mask_of(modulus), KNOWN, *PRIMES])
    require(
        (work / "powers.flags").read_bytes() == bytes(len(values) + 1),
        "a known prime power failed",
    )


def check_origins(records, ring, sc):
    """Reconstruct each archived kind of incidence before direct numerical powering."""
    kinds = {m: tag for m, _, tag in records}
    require(
        Counter(kinds.values()) == {"o": 479, "c": 16, "r": 1},
        "wrong source classification",
    )
    masks = np.array(sorted(kinds), dtype=np.uint64)
    batch = np.empty(len(masks), dtype=[("mask", "<u8"), ("weight", "<i8")])
    batch["mask"] = masks
    batch["weight"] = 1
    table, inv, _ = base_tables(sc)
    table = table.astype(np.uint16)
    found = {row[0] for row in scalar_circles(batch, ring, sc, table, inv)}
    require(
        found == {m for m, k in kinds.items() if k == "o"},
        "incorrect scalar-circle membership",
    )
    masks = np.array(sorted(set(kinds) - found), dtype=np.uint64)
    basis = circle_basis(ring, sc)[2:]
    secondary = compact_circles(
        masks, np.ones(len(masks), dtype=int), 4, ring, sc, table, inv, basis
    )
    found = {
        m
        for m, _, params, factors in secondary
        if params[1] and all(p == m or p.bit_length() <= 21 for p, e in factors)
    }
    require(
        found == {m for m, k in kinds.items() if k == "c"},
        "incorrect split nonreal compact membership",
    )
    # The canonical real-circle row number is q*b+c.
    b, c = divmod(627965, Q)
    A, H, _, V = basis
    J = A + sc[b] * H + sc[c] * V
    high = [place_mask(p) for p, e in J.factor()[1] for _ in range(e) if p.degree() > 2]
    require(
        high == [m for m, k in kinds.items() if k == "r"],
        "incorrect real compact membership",
    )


def multipliers(
    args, rows, coordinates, logs, scalar_coordinates, scalar_logs, modulus
):
    """Evaluate all signed calibrated factors of each primary pencil in H."""
    keys = sorted(logs)
    column = {m: len(scalar_logs) + j for j, m in enumerate(keys)}
    columns = []
    weights = []
    pointers = [0]
    offsets = []
    residual = []
    for _, scalars, quartics, sextics in rows:
        known = [(j, scalar_logs[j], e) for j, e in scalars.items()]
        known.extend(
            (column[m], logs[m], e) for m, e in quartics.items() if m in column
        )
        offsets.append(sum(log * e for _, log, e in known) % C)
        columns.extend(j for j, _, e in known)
        weights.extend(e for j, _, e in known)
        pointers.append(len(columns))
        residual.append(
            sextics | {m: e for m, e in quartics.items() if m not in column}
        )
    work = args.work
    (work / "value.bank").write_bytes(scalar_coordinates + coordinates)
    for n, v, d in [
        ("pointers", pointers, "<u4"),
        ("columns", columns, "<u4"),
        ("weights", weights, "<i4"),
    ]:
        np.asarray(v, dtype=d).tofile(work / n)
    native(
        args.product_backend,
        [
            work / s
            for s in ("value.bank", "pointers", "columns", "weights", "multipliers")
        ],
        [mask_of(modulus)],
    )
    return offsets, (work / "multipliers").read_bytes(), residual


def baseline(
    args,
    model,
    ext,
    sc,
    root,
    scalar_logs,
    receipt,
):
    """Compute (V^2^275 S)^q with both signs of the small-factor quotient."""
    ring = ext.context()
    x = ring.gen()
    (quartic,) = [
        v
        for v in read_data("height-two-sparse-pencils.json")
        if (v["u"], v["v"], v["root"], v["j"]) == (6, 246, "seroussi", 643)
    ]
    V = ring([sc[i] for i in quartic["p"]])
    other, rem = divmod(root.pow_mod(1 << 643, ext), V)
    require(rem.is_zero(), "missing literal quartic at shift 643")
    value = frobenius(other, 275, ring, ext)
    a, b, c, d = ext, value, ring.zero(), ring.one()
    while b.degree() > 1220:
        quotient, remainder = divmod(a, b)
        a, b, c, d = b, remainder, d, c + quotient * d
    require(value * d % ext == b and b.gcd(d).is_one(), "invalid shift-275 fraction")
    small = {}
    small_value = ring.one()
    small_log = 0
    lookup = dict(
        zip(
            np.frombuffer(labels(), "<u4").tolist(),
            range(len(scalar_logs)),
            strict=True,
        )
    )
    for sign, side in [(1, b), (-1, d)]:
        divisors = side.gcd(x.pow_mod(Q * Q, side) + x)
        for p, e in divisors.factor()[1]:
            require(
                e == 1 and side % (p * p) != 0, "unexpected small-factor multiplicity"
            )
            key = bits(p[0] ** 2) if p.degree() == 1 else place_mask(p) - (1 << 20)
            small[place_mask(p)] = sign
            small_log += (
                sign
                * scalar_logs[lookup[key]]
                * (pow(2, -1, C) if p.degree() == 1 else 1)
            )
            small_value = small_value * (p if sign == 1 else p.inverse_mod(ext)) % ext
    require(
        small == {int(m): e for m, e in receipt["fraction_base_terms"].items()},
        "incorrect low factors",
    )
    P = unpack(0x15D0ACFBA70138F2, ring, sc)
    require(
        P.is_irreducible() and d % P == 0 and d.degree() == 8,
        "wrong denominator sextic",
    )
    ell = int(
        read_data("height-two-quartic-cofactor.json")["cofactor_exponent_to_anchor"]
    )
    log = (Q * (small_log + (ell << 275))) % C
    value = (V.pow_mod(1 << 275, ext) * small_value % ext).pow_mod(Q, ext)
    coordinate = int(receipt["baseline_coordinate"], 16)
    require(log == int(receipt["j275_baseline"]), "shift-275 baseline logarithm")
    native_checks(args.norm_backend, model, {place_mask(value): (coordinate, log)})
    return polynomial(coordinate), log


def main(args):
    args.work.mkdir(parents=True, exist_ok=True)
    rec = read_data(NAME)
    model, ext, sc, _, _ = read_model()
    ring = ext.context()
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % ext
    modulus, anchor = binary_field()
    (common,) = [v for v in read_data("frobenius-models.json") if v["q"] == Q]
    r = polynomial(int(common["sparse_root_hex"]["seroussi"], 16))
    src = Sources()
    mask = int(rec["sextic_457"], 16)
    P = unpack(mask, ring, sc)
    Y = root.pow_mod(1 << 457, ext)
    require(
        P.is_irreducible() and Y % P == 0 and Y % (P * P) != 0,
        "incorrect sextic incidence",
    )
    lifted = K([src.embed[bits(v)] for v in P])
    src.target = min(
        (p for p, e in lifted.factor()[1]), key=lambda p: tuple(bits(c) for c in p)
    )
    require(
        src.target.degree() == 3 and src.coefficient_norm(src.target) == mask,
        "incorrect relative cubic",
    )
    rows = src.equations()
    places = {m for _, _, qs, _ in rows for m in qs}
    require(
        (len(rows), len(places), sum(len(h) for _, _, _, h in rows))
        == (1026, 527715, 338),
        "incorrect primary census",
    )
    logs = {m: int(e) for m, e, _ in rec["quartics"]}
    require(
        len(logs) == 496
        and logs.keys() <= places
        and all(gcd(e, C) == 1 for e in logs.values()),
        "incorrect quartic calibrations",
    )
    real_mask = 0x1D2A6E56E96
    require(
        [qs[real_mask] for _, _, qs, _ in rows if real_mask in qs] == [1],
        "the real compact has incorrect signed multiplicity",
    )
    check_origins(rec["quartics"], ring, sc)
    keys = sorted(logs)
    coordinates, flags = direct(
        args.quartic_backend,
        [[m, 1] for m in keys],
        packed([logs[m] for m in keys], 118),
    )
    require(flags == bytes(len(keys)), "nonprimitive calibrated quartic")
    print("All 496 quartic logarithms and full orders passed.")
    scalar_logs = cofactor_exponents(BASE_LOGS)
    scalar_coordinates = args.scalar_coordinates.read_bytes()
    require(
        sha256(scalar_coordinates).hexdigest()
        == read_data("height-two-cubic-census.json")["coordinates_sha256"],
        "incorrect scalar coordinates",
    )
    offsets, raw, residual = multipliers(
        args, rows, coordinates, logs, scalar_coordinates, scalar_logs, modulus
    )
    require(
        sha256(raw).hexdigest() == rec["coordinates_sha256"],
        "incorrect numerator multipliers",
    )
    values = decode_coordinates(raw)
    minimum = min(map(len, residual))
    best = [i for i, z in enumerate(residual) if len(z) == minimum]
    require(
        minimum == 482
        and [[i, rows[i][0]] for i in best] == rec["minimum_rows"]
        and Counter(len(rows[i][3]) for i in best) == {0: 4, 1: 1},
        "incorrect minimum rows",
    )
    for i in best:
        signed = {m: -e for m, e in residual[i].items()}
        signed[mask] = Q
        known = signed_product(signed, ext, sc)
        native_checks(
            args.norm_backend,
            model,
            {place_mask(known): (mask_of(values[i]), offsets[i])},
        )
    (args.work / "sextic.mask").write_bytes(packed([mask], 8))
    native(
        args.quartic_backend,
        [
            "--degree",
            "6",
            args.work / "sextic.mask",
            args.work / "sextic.coordinate",
            args.work / "sextic.flags",
        ],
        [*model_parameters(common, (6, 246)), mask_of(anchor), *PRIMES],
    )
    (P_coord,) = decode_coordinates((args.work / "sextic.coordinate").read_bytes())
    require(mask_of(P_coord) == int(rec["coordinate_457"], 16), "incorrect sextic norm")
    check_powers(args, values, offsets, modulus, anchor)
    P_power = P_coord.pow_mod(Q, modulus)
    check_powers(
        args,
        [P_power * v.xgcd(modulus)[1] % modulus for v in values],
        None,
        modulus,
        anchor,
    )
    k457 = read_data("seroussi-shift457.json")["multiplier"]
    kpow = polynomial(int(k457["coordinate"], 16)).pow_mod(Q, modulus)
    all457 = [(Q * int(k457["log"]) + e) % C for e in offsets]
    whole457 = [kpow * v % modulus for v in values]
    check_powers(args, whole457, all457, modulus, anchor)
    R = r.pow_mod(10 << 467, modulus)
    check_powers(
        args,
        [R * v.xgcd(modulus)[1] % modulus for v in whole457],
        None,
        modulus,
        anchor,
    )
    base_value, base_log = baseline(
        args,
        model,
        ext,
        sc,
        root,
        scalar_logs,
        rec,
    )
    prior = read_data("seroussi-sextic-frontier.json.gz")
    raw = args.prior_multipliers.read_bytes()
    require(
        sha256(raw).hexdigest() == prior["multipliers_sha256"],
        "incorrect shift-275 coordinate input",
    )
    whole275 = [
        base_value * v.xgcd(modulus)[1] % modulus for v in decode_coordinates(raw)
    ]
    all275 = [(base_log - int(e)) % C for _, e in prior["offsets"]]
    require(len(whole275) == len(all275) == 990, "incorrect shift-275 count")
    check_powers(args, whole275, all275, modulus, anchor)
    R = r.pow_mod(10 << 928, modulus)
    check_powers(
        args,
        [R * v.xgcd(modulus)[1] % modulus for v in whole275],
        None,
        modulus,
        anchor,
    )
    exponents = all275 + [(e << 461) % C for e in all457]
    require(
        rec["root_power"] == [10, 928]
        and exponents == list(map(int, rec["exponents"])),
        "incorrect aligned exponent list",
    )
    d = 1
    for i, e in enumerate(exponents):
        d = d * e % C
        for a in exponents[:i]:
            d = d * (e - a) % C
    require(
        d == int(rec["discriminant"]) and gcd(d, C) == 1, "nonunit aligned discriminant"
    )
    print(
        "Verified all 2,016 signed whole-root multipliers, all residual primary powers and the unit discriminant."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (
        "work",
        "scalar-coordinates",
        "prior-multipliers",
        "quartic-backend",
        "order-backend",
        "norm-backend",
        "product-backend",
    ):
        parser.add_argument("--" + name, type=Path, required=True)
    main(parser.parse_args())
