"""Replay the Product shift-1012 equation and 248 primitive translation-line norms.

Pass the executable built from check_1229_seroussi_quartic_orders.cpp (NTL).
For the complete input census add --filter (the executable built from
check_1229_seroussi_quartic_root_incidence.cpp) and --singles (singles.npy
from check_1229_seroussi_real_compact_catalogue.py). Requires python-flint
0.9.0, NumPy and SymPy. --export writes the individual cofactor logarithms.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS
from check_1229_seroussi_eleven_circle_logs import logarithms
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_private_quartic_calibrations import TranslationQuartics
from check_1229_seroussi_quartic_direct_targets import binary_polynomial, frobenius, read_model
from check_1229_seroussi_quartic_root_lines import Pencil, Q
from check_1229_seroussi_quartic_sibship import fibre_log, known_real, scalar_rows
from check_1229_seroussi_real_compact_catalogue import digest, native, norm_parameters, write_logs
from check_1229_seroussi_large_places import packed, unpack
from check_1229_weight99_fractions import norm_map
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from lookup_1229_seroussi_quartic_companion import _pencil_logs, _sorted_pencil_masks

P4 = 0x127de578b8c
O8 = 0x13a7089cb36f527b3dad5
CIRCLE = [1, 154139, 154253, 590]
INV_Q = pow(Q, -1, COFACTOR)


def full_census(sources, singles, program, work):
    require(digest(singles) == read_data("seroussi-real-compact-catalogue.json")[
        "exports_sha256"]["singles.npy"], "real singleton catalogue fingerprint")
    real = np.load(singles)[:, 0]
    new = [r[0] for r in read_data("seroussi-quartic-sibling-logs.json.gz")["rows"]]
    masks = sorted(set(map(int, _sorted_pencil_masks()[0])) |
                   set(map(int, real[real >> 40 == 1])) | set(new))
    require(len(masks) == 525053, "incorrect calibration bank size")
    src, dest = work/"bank.tsv", work/"hits.tsv"
    src.write_text("".join(f"{m} 1\n" for m in masks))
    subprocess.run([program.resolve(), "--translation", src, dest], check=True)
    require(dest.read_text() == "".join(f"{m} 1\n" for m, _ in sources),
            "translation-line determinant census differs")


def source_logs(pencil, sources):
    ordinary, columns = _sorted_pencil_masks()
    column_logs = _pencil_logs()
    values = known_real(pencil, [(m, r) for m, r in sources if r >= 0])
    for m, r in sources:
        if r == -1:
            j = ordinary.searchsorted(m)
            require(j < len(ordinary) and ordinary[j] == m, "pencil seed missing")
            values[m] = column_logs[columns[j]]
        elif r == -2:
            values[m] = fibre_log(m, pencil)
    require(len(values) == len(sources) and None not in values.values(),
            "unverified quartic seed logarithm")
    return values


def circle_sums(pencil, forms, scalars, index):
    """Evaluate all requested finite circles using their 1,025 scalar labels."""
    field = pencil.field
    unit = np.flatnonzero(field.norm(np.arange(Q*Q, dtype=np.int64)) == 1)
    root = np.zeros(Q, dtype=np.int64)
    root[field.squares] = np.arange(Q)
    totals = {}
    for form in forms:
        a, b, bar_b, c = form
        require(a == 1 and bar_b == field.bar(b) and c < Q, "invalid finite circle")
        points = bar_b ^ field.mul(unit, root[int(field.norm(np.int64(b))) ^ c])
        require(len(np.unique(points)) == Q+1 and np.all(
            (field.norm(points) ^ field.mul(b, points) ^ field.mul(bar_b, field.bar(points)) ^ c) == 0),
            "incorrect circle points")
        z = field.square(points) ^ points ^ pencil.eta
        trace, const = z ^ field.bar(z), field.norm(z ^ 246)
        require(np.all((trace > 0) & (trace < Q) & (const > 0)), "invalid fixed quartic")
        t = pencil.table[pencil.table[6, trace], field.inverses[const]]
        n = pencil.table[pencil.table[6, 6], field.inverses[const]]
        terms = sum(scalars[index[int(i)*Q+int(j)]] for i, j in zip(t, n))
        totals[form] = ((terms - len(points))*INV_Q - 2)*INV_Q % COFACTOR
    return totals


def native_powers(backend, work, degree, values, pin=None):
    """Compute every norm from its packed polynomial and check its cofactor log."""
    files = [work/f"d{degree}.{suffix}" for suffix in ("masks", "coords", "flags", "logs")]
    width = 8 if degree <= 6 else 16
    masks = sorted(values)
    files[0].write_bytes(b"".join(m.to_bytes(width, "little") for m in masks))
    write_logs(files[3], [1, *(values[m] for m in masks)])
    if pin is not None:
        require(sha256(files[0].read_bytes()+files[3].read_bytes()).hexdigest() == pin,
                "incorrect masks or numerical logs")
    native(backend, ["--degree", str(degree), *files], norm_parameters())
    require(files[2].read_bytes() == bytes(len(masks)+1) and
            all(gcd(v, COFACTOR) == 1 for v in values.values()), "nonprimitive norm")
    raw = files[1].read_bytes()
    require(len(raw) == 160*len(masks), "incorrect coordinate bank length")
    return {m:polynomial(int.from_bytes(raw[160*i:160*(i+1)], "little"))
            for i, m in enumerate(masks)}


def product(pencil, compact_log, scalars, index, backend, work):
    model, field, sc, _, _ = read_model()
    ring = field.context()
    local = int(model["sparse_root_hex"]["product"], 16)
    root = binary_polynomial(local, ring) % field
    require(sum((root.pow_mod(i, field) for i in (27,50,77,1229)), ring.one()).is_zero(),
            "incorrect Product pentanomial")
    rep = frobenius(root, 1012, ring, field)
    p, o = (unpack(m, ring, sc) for m in (P4, O8))
    unit, factors = rep.factor()
    places = {packed(f):f for f, mult in factors if mult == 1}
    require(rep.degree() == 1228 and len(places) == len(factors) == 9 and P4 in places and
            sorted(f.degree() for f in places.values()) == [1,1,3,4,15,69,102,377,656],
            "incorrect shift-1012 factors or multiplicities")
    linear = sorted(m for m, f in places.items() if f.degree() == 1)
    require(linear == [0x421,0x562] and O8 not in places, "incorrect literal linears or octic")
    top = ring.one()
    for m, f in places.items():
        if m not in [P4, *linear]:
            top *= f
    stripped = top*o.inverse_mod(field) % field
    assoc = (p*o)*places[linear[0]]*places[linear[1]]
    require(unit*assoc*stripped % field == rep, "incorrect signed Product equation")
    norm = norm_map(ring, field)
    require(norm(assoc)*norm(stripped) % field == rep.pow_mod(10, field),
            "signed Product equation fails after original-field norm")

    compact = packed(p*o)
    lin_logs = {m:scalars[index[int(pencil.table[m % Q,m % Q])]]*pow(2,-1,COFACTOR)
                % COFACTOR for m in linear}
    log = [*lin_logs.values(), compact_log]
    coords = native_powers(backend, work, 1, lin_logs)
    coords.update(native_powers(backend, work, 12, {compact:compact_log}))
    binary, w0 = binary_field()
    common, = (r for r in read_data("frobenius-models.json") if r["q"] == Q)
    r = polynomial(int(common["sparse_root_hex"]["product"],16))
    require(r.compose_mod(polynomial(int(model["certified_generator_hex"],16)),
                          polynomial(int(model["binary_modulus_hex"],16))) == polynomial(local),
            "incorrect Product generator embedding")
    beta = r.pow_mod(10 << 1012, binary)
    offsets = []
    for bits in range(8):
        val, exp = polynomial(1), 0
        for i, m in enumerate([*linear, compact]):
            if bits >> i & 1:
                val, exp = val*coords[m] % binary, exp+log[i]
        exp %= COFACTOR
        residual = beta*val.xgcd(binary)[1] % binary
        require(val.pow_mod(KNOWN, binary) == w0.pow_mod(KNOWN*exp, binary) and
                (not bits or all(val.pow_mod(GROUP//p, binary) != 1 for p in PRIMES)) and
                all(residual.pow_mod(GROUP//p, binary) != 1 for p in PRIMES),
                "incorrect Product multiplier or residual primary power")
        offsets.append(exp)
    require(all(gcd(a-b, COFACTOR) == 1 for a, b in combinations(offsets, 2)),
            "nonunit difference between Product offsets")
    print("Primitive Product quartic–octic pair and seven primitive nonempty offsets.")
    print("All eight residuals retain the four known primes; their indices have product dividing C.")


def check(args, work):
    receipt = read_data("product-translation-line.json.gz")
    sources = receipt["source_rows"]
    require(len(sources) == len({m for m, _ in sources}) == 496 and sources == sorted(sources),
            "invalid incident bank masks")
    if args.filter:
        full_census(sources, args.singles, args.filter, work)
    pencil, geometry = Pencil(), TranslationQuartics()
    known = source_logs(pencil, sources)
    circles = {}
    for m in known:
        hit = geometry.private_incidence(m)
        require(hit is not None, "recorded seed has no incidence")
        circle, factors = hit
        require(tuple(circle) not in circles, "duplicate source circle")
        circles[tuple(circle)] = factors
    require(Counter(tuple((m.bit_length()-1)//10 for m in fs) for fs in circles.values()) ==
            {(4,4,4):250, (4,8):246}, "incorrect compact degrees")
    require(geometry.private_incidence(P4) == (CIRCLE, [P4,O8]), "incorrect Product compact")
    others = sorted({m for fs in circles.values() for m in fs if m >> 40 == 1 and m not in known})
    scalar = scalar_rows(np.array(others, dtype=np.int64), pencil)
    require(len(scalar) == 2, "incorrect scalar companions")
    known.update(zip((r[0] for r in scalar), logarithms(scalar), strict=True))
    scalars = cofactor_exponents(BASE_LOGS)
    index = {v:i for i, (v,) in enumerate(struct.iter_unpack("<I", labels()))}
    totals = circle_sums(pencil, [*circles, tuple(CIRCLE)], scalars, index)
    output = {}
    for circle, factors in circles.items():
        rest = [v for v in factors if v not in known]
        if len(rest) == 1:
            m, = rest
            require(m not in output and unpack(m, pencil.ring, pencil.sc).is_irreducible(),
                    "duplicate or reducible output")
            output[m] = (totals[circle]-sum(known[v] for v in factors if v in known)) % COFACTOR
    require(Counter((m.bit_length()-1)//10 for m in output) == {4:2, 8:246},
            "incorrect individual outputs")
    for d in [4, 8]:
        selected = {m:e for m,e in output.items() if m >> (10*d) == 1}
        native_powers(args.orders, work, d, selected, receipt["outputs_sha256"][str(d)])
    print("Two individual quartics and 246 individual octics have exact index one.")
    product(pencil, totals[tuple(CIRCLE)], scalars, index, args.orders, work)
    if args.export:
        args.export.write_text("".join(f"{m} {output[m]}\n" for m in sorted(output)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=Path)
    parser.add_argument("--filter", type=Path)
    parser.add_argument("--singles", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if bool(args.filter) != bool(args.singles):
        parser.error("--filter and --singles are used together")
    with TemporaryDirectory() as tmp:
        check(args, Path(tmp))
