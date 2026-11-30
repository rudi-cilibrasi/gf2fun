"""Verify the 1,508 newly calibrated quartic norms and a signed Seroussi contraction.

Requires CPython 3.11, NumPy, python-flint 0.9.0 and SymPy. Pass the NTL
backend compiled from check_1229_seroussi_quartic_orders.cpp as --orders for
the independent powers. --frontier takes the cubic relation forest's signed
TSV. --census additionally checks every quartic edge using singles.npy from
the published real compact catalogue (pass its directory as --real-dir).
"""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from census_1229_seroussi_eleven_compact_pencils import search as compact_search
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS
from check_1229_seroussi_eleven_circle_logs import direct, logarithms, search
from check_1229_seroussi_eleven_siblings import image, translate
from check_1229_seroussi_eleven_compact_pencils import native
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, packed, unpack
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_quartic_root_incidence import FRONTIER_SHA
from check_1229_seroussi_quartic_root_lines import Pencil
from check_1229_seroussi_real_compact_catalogue import (
    circle,
    digest,
    low_lookup,
    norm_parameters,
    pencil_values,
)
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from lookup_1229_seroussi_quartic_companion import (
    _pencil_logs,
    _sorted_pencil_masks,
    quartic_log,
)
from period_coordinate import mask_of
from seroussi_quartic_pullbacks import children

TWO_Q_INV = pow(2 * Q, -1, COFACTOR)
Q_INV = pow(Q, -1, COFACTOR)
WIDTH = 118
RECEIPT = "seroussi-quartic-sibling-logs.json.gz"


def batches(masks, size=30000):
    for start in range(0, len(masks), size):
        yield masks[start : start + size]


def scalar_rows(masks, pencil):
    data = np.empty(len(masks), dtype=[("mask", "<u8"), ("weight", "<i8")])
    data["mask"], data["weight"] = masks, 1
    return search(data, pencil.ring, pencil.sc, pencil.table, pencil.field.inverses)


def images(masks, pencil):
    smaller = np.minimum(masks, translate(masks, 4))
    unique, reverse = np.unique(smaller, return_inverse=True)
    parents = image(
        unique, translate(unique, 4), 4, pencil.table, pencil.field.inverses, pencil.sc
    )
    return parents[reverse]


def known_real(pencil, rows):
    scalars = np.asarray(cofactor_exponents(BASE_LOGS), dtype=object)
    k, real, _, values, at_infinity = pencil_values(scalars)
    low = low_lookup(pencil.table, scalars)
    A, H, _, V = circle_basis(pencil.ring, pencil.sc)[2:]
    known = {}
    for mask, r in rows:
        b, c = divmod(r, Q)
        require(
            b <= Q and (b == Q or pencil.table[b, b] != c), "singular recorded circle"
        )
        compact = (H if b == Q else A + pencil.sc[b] * H) + pencil.sc[c] * V
        factors = [packed(f) for f, e in compact.factor()[1] for _ in range(e)]
        require([m for m in factors if m >= Q**3] == [mask], "incorrect real quartic")
        points = circle(k, real, int(b < Q), real[b] if b < Q else 1, real[c])
        e = (sum(values[points]) + (at_infinity if b == Q else 0) - 2) * TWO_Q_INV
        known[mask] = (e - sum(low[m] for m in factors if m < Q**3)) % COFACTOR
    return known


def derive(receipt, pencil):
    rows = np.asarray(receipt["rows"], dtype=np.int64)
    targets, a, b, i = rows.T
    require(
        len(np.unique(targets)) == len(rows) == 1508
        and np.all(a < b)
        and np.array_equal(translate(a, 4), b)
        and np.array_equal(images(a, pencil), i),
        "quartic seed, sibling or image differs",
    )
    require(
        np.all((targets == a) | (targets == b) | (targets == i)),
        "output outside its edge",
    )
    support = set(map(int, targets))
    seed = set(np.unique(rows[:, 1:])) - support
    A, S, I = receipt["branch"]["places"]
    seed.add(S)
    require(
        all(
            unpack(int(m), pencil.ring, pencil.sc).is_irreducible()
            for m in set(rows.flat) | {A, S, I}
        ),
        "a claimed place is reducible",
    )
    logs = known_real(pencil, receipt["real_inputs"])
    masks, columns = _sorted_pencil_masks()
    base = _pencil_logs()
    for m in seed:
        j = masks.searchsorted(m)
        if j < len(masks) and masks[j] == m:
            logs[m] = base[columns[j]]
    missing = sorted(seed - logs.keys())
    sr = scalar_rows(missing, pencil)
    require(
        len(sr) == len(missing) and {r[0] for r in sr} == set(missing),
        "a required scalar circle or fixed quartic is missing",
    )
    logs.update(zip((r[0] for r in sr), logarithms(sr), strict=True))
    controls = [(int(v), False) for v in targets[::13]] + [
        (r[0], True) for r in sr[::13] if len(r) > 2
    ]
    for m, expected in controls:
        result = trace_criterion(m, pencil)
        require(
            result is None or result == expected,
            "relative trace criterion disagrees with scalar matrix",
        )

    require(
        set(logs) == seed
        and next(r[2:] for r in sr if r[0] == S) == receipt["sibling_scalar"],
        "incorrect input list or literal sibling",
    )
    require(
        not scalar_rows(targets, pencil)
        and not np.isin(targets, masks, kind="sort").any(),
        "an output occurs in the scalar or pencil catalogue",
    )
    basis = circle_basis(pencil.ring, pencil.sc)[2:]
    alternate = compact_search(
        targets,
        np.ones_like(targets),
        4,
        pencil.ring,
        pencil.sc,
        pencil.table,
        pencil.field.inverses,
        basis,
    )
    require(
        not any(params[1] == 0 for _, _, params, _ in alternate),
        "output is a real compact factor",
    )
    derived = {}
    for m, l, r, im in rows.tolist():
        derived[m] = (
            (logs[l] + logs[r]) * Q + 2
            if m == im
            else (logs[im] - 2) * Q_INV - logs[r if l == m else l]
        ) % COFACTOR
    require(all(gcd(e, COFACTOR) == 1 for e in derived.values()), "nonunit quartic")
    return derived, logs[S]


def direct_checks(backend, pencil, receipt, derived, sibling_log):
    ordered = sorted(derived)
    exps = b"".join(derived[m].to_bytes(WIDTH, "little") for m in ordered)
    require(
        sha256(exps).hexdigest() == receipt["new_logs_sha256"], "changed cofactor logs"
    )
    if backend:
        coords, fail = direct(backend, [(m,) for m in ordered], exps)
        require(
            not any(fail)
            and sha256(coords).hexdigest() == receipt["norm_coordinates_sha256"],
            "independent quartic orders or norms failed",
        )
    require(receipt["exceptional_indices"] == [], "unexpected exceptional indices")

    branch = receipt["branch"]
    A, S, I = branch["places"]
    require(
        int(translate(np.array([A]), 4)[0]) == S
        and int(images(np.array([A]), pencil)[0]) == I,
        "incorrect signed branch",
    )
    field, base = binary_field()
    w = polynomial(int(branch["sibling"][0], 16))
    if backend:
        buf, flags = direct(backend, [(S,)], sibling_log.to_bytes(WIDTH, "little"))
        require(
            not any(flags) and int.from_bytes(buf, "little") == mask_of(w),
            "incorrect sibling norm",
        )
    delta = base.pow_mod(GROUP - 2, field) * w.pow_mod(GROUP - Q, field) % field
    e = (-2 - Q * sibling_log) % COFACTOR
    if backend:
        with TemporaryDirectory() as directory:
            work = Path(directory)
            masks, coords, flags = (
                work / name for name in ("masks", "coords", "flags")
            )
            masks.write_bytes(A.to_bytes(8, "little") + I.to_bytes(8, "little"))
            native(backend, ["--degree", "4", masks, coords, flags], norm_parameters())
            raw = coords.read_bytes()
            require(len(raw) == 320, "incorrect pair coordinates")
            wa, wi = (
                polynomial(int.from_bytes(raw[j : j + 160], "little")) for j in (0, 160)
            )
            require(
                wa.pow_mod(Q, field) == wi * delta % field,
                "literal signed quotient failed in the original field",
            )
    values = {"sibling": (w, sibling_log), "increment": (delta, e)}
    for name, sign in [("degree11", 1), ("degree44", -1), ("whole", -1)]:
        prior = read_data("seroussi-cubic-relation-forest.json")["multipliers"][name]
        factor = delta if sign == 1 else delta.xgcd(field)[1]
        values[name] = (
            polynomial(int(prior["coordinate"], 16)) * factor % field,
            (int(prior["log"]) + sign * e) % COFACTOR,
        )
    for name, (z, l) in values.items():
        require(
            branch[name] == [hex(mask_of(z)), str(l), 1]
            and gcd(l, COFACTOR) == 1
            and z.pow_mod(KNOWN, field) == base.pow_mod(KNOWN * l, field)
            and all(not z.pow_mod(GROUP // p, field).is_one() for p in PRIMES),
            "incorrect exponent or order for " + name,
        )


def native_frontier(path, receipt):
    require(digest(path) == FRONTIER_SHA, "incorrect signed support")
    a, s, i = receipt["branch"]["places"]
    count = 0
    masks = np.empty(9707505, dtype=np.int64)
    found = {}
    with path.open() as source:
        for line in source:
            m, w = map(int, line.split())
            if m >> 40 == 1:
                masks[count] = m
                count += 1
                if m in (a, s, i):
                    found[m] = w
    require(
        count == len(masks)
        and np.all(masks[:-1] < masks[1:])
        and found == {a: Q, i: Q},
        "incorrect signed weights of the two native places",
    )
    return masks


def census(pencil, receipt, work, targets):
    ordinary, _ = _sorted_pencil_masks()
    real = np.load(work / "singles.npy")
    require(
        digest(work / "singles.npy")
        == read_data("seroussi-real-compact-catalogue.json")["exports_sha256"][
            "singles.npy"
        ],
        "real compact source fingerprint",
    )
    real = real[real[:, 0] >> 40 == 1, 0]
    explicit = np.union1d(ordinary.astype(np.int64), real.astype(np.int64))

    def known(masks):
        return set(map(int, masks[np.isin(masks, explicit, kind="sort")])) | {
            row[0] for row in scalar_rows(masks, pencil)
        }

    found = {}
    directions = Counter()

    def inspect(a, b, i, incoming):
        second_known = known(b)
        other_known = known(a if incoming else i)
        for left, right, parent in zip(a, b, i):
            known_right = right in second_known
            known_other = (left if incoming else parent) in other_known
            if known_right == known_other:
                continue
            if incoming:
                missing = left if known_right else right
            else:
                missing = parent if known_right else right
            require(missing not in found, "a quartic was derived twice")
            found[int(missing)] = [
                int(min(left, right)),
                int(max(left, right)),
                int(parent),
            ]
            directions[incoming] += 1

    for ms in batches(explicit):
        ss = translate(ms, 4)
        selected = ss != ms
        if selected.any():
            a = ms[selected]
            inspect(a, ss[selected], images(a, pencil), False)
        parents, child = children(ms, pencil.table, pencil.field.inverses, pencil.trace)
        inspect(child, translate(child, 4), parents, True)
    require(
        [[m, *v] for m, v in sorted(found.items())] == receipt["rows"]
        and directions == {False: 986, True: 522},
        "global census differs",
    )
    print(
        "Recovered all 1508 new quartics from the two explicit seed banks.", flush=True
    )
    # P=(X²+X+246)²+t(X²+X+246)+v is irreducible precisely under
    # the two binary trace conditions (first the quadratic, then its lift).
    table, field = pencil.table, pencil.field
    fixed = []
    for t in np.flatnonzero(pencil.trace):
        v = np.arange(Q, dtype=np.int64)
        v = v[pencil.trace[table[v, field.inverses[field.squares[t]]]] != 0]
        fixed.extend(
            (1 << 40)
            ^ ((t ^ 1) << 20)
            ^ (t << 10)
            ^ (v ^ table[t, 246] ^ field.squares[246])
        )
    require(len(fixed) == 1 << 18, "incorrect fixed parent count")
    split_count = paired = 0
    for ms in batches(np.asarray(fixed, dtype=np.int64)):
        _, a = children(ms, table, field.inverses, pencil.trace)
        b = translate(a, 4)
        scalar = {
            row[0]
            for row in scalar_rows(np.concatenate((a, b)), pencil)
            if len(row) > 2
        }
        left = np.isin(a, list(scalar))
        right = np.isin(b, list(scalar))
        require(np.array_equal(left, right), "fixed-parent sibling asymmetry")
        split_count += len(a)
        paired += int(np.count_nonzero(left))
    require((split_count, paired) == (130852, 128), "fixed-parent circle census")
    if targets is None:
        return
    edges = set()
    count_parents = 0
    for ms in batches(targets):
        mates = translate(ms, 4)
        require(np.all(mates != ms), "unexpected fixed target")
        parents = images(ms, pencil)
        ks, ki = known(mates), known(parents)
        for a, b, i in zip(ms, mates, parents):
            require(not (b in ks and i in ki), "two known forward partners")
            if b in ks:
                edges.add((min(a, i), max(a, i)))
            if i in ki:
                edges.add((min(a, b), max(a, b)))
        parents, a = children(ms, pencil.table, pencil.field.inverses, pencil.trace)
        b = translate(a, 4)
        ka, kb = known(a), known(b)
        count_parents += len(a)
        for x, y, z in zip(a, b, parents):
            require(not (x in ka and y in kb), "two known inverse partners")
            if x in ka:
                edges.add((min(y, z), max(y, z)))
            if y in kb:
                edges.add((min(x, z), max(x, z)))
    graph = defaultdict(set)
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    places = np.fromiter(graph, dtype=np.int64)
    support = set(places[np.isin(places, targets, kind="sort")].tolist())
    sizes = Counter()
    double = []
    while graph:
        root = next(iter(graph))
        component = {root}
        stack = [root]
        while stack:
            here = stack.pop()
            more = graph.pop(here) - component
            component.update(more)
            stack.extend(more)
        sizes[len(component)] += 1
        native = component & support
        if len(native) > 1:
            double.append(native)
    a, _, i = receipt["branch"]["places"]
    require(
        len(edges) == 28261
        and count_parents == 4852112
        and sizes == {2: 28219, 3: 21}
        and double == [{a, i}],
        "signed quartic fibre graph differs",
    )
    print(
        "Replayed all 28261 edges, with one component containing two signed quartic places.",
        flush=True,
    )


def trace_criterion(mask, pencil):
    """Test the relative-trace equation when both four-point orbits are disjoint."""
    f = unpack(mask, pencil.ring, pencil.sc)
    x = pencil.ring.gen()
    y = (x * x + x + pencil.sc[246]).inverse_mod(f) * pencil.sc[6] % f

    def orbit(z):
        a = [z]
        for _ in range(3):
            a.append(a[-1].pow_mod(Q, f))
        return a

    xx, yy = orbit(x), orbit(y)
    if any(z == y for z in yy[1:]) or any(z == t for z in xx for t in yy):
        return None
    den = (xx[0] + xx[2]) * (yy[1] + yy[3]) % f
    z = (xx[0] + yy[1]) * (xx[2] + yy[3]) * den.inverse_mod(f) % f
    return (z + z.pow_mod(Q, f)).is_one()


def fibre_log(mask, pencil):
    """Derive an individual log using the direct catalogues and one quartic fibre."""
    if mask >> 40 != 1 or not unpack(mask, pencil.ring, pencil.sc).is_irreducible():
        raise ValueError("expected a monic irreducible packed quartic")
    direct = quartic_log(mask, pencil)
    if direct is not None:
        return direct
    ms = np.array([mask], dtype=np.int64)
    mate = int(translate(ms, 4)[0])
    if mate != mask:
        image = int(images(ms, pencil)[0])
        l = quartic_log(mate, pencil)
        if l is not None:
            v = quartic_log(image, pencil)
            if v is not None:
                return ((v - 2) * Q_INV - l) % COFACTOR
    _, child = children(ms, pencil.table, pencil.field.inverses, pencil.trace)
    if len(child):
        l = quartic_log(int(child[0]), pencil)
        if l is not None:
            v = quartic_log(int(translate(child, 4)[0]), pencil)
            if v is not None:
                return (Q * (l + v) + 2) % COFACTOR
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--lookup", type=lambda s: int(s, 0), help="test one monic irreducible quartic"
    )
    ap.add_argument("--orders", type=Path)
    ap.add_argument("--frontier", type=Path)
    ap.add_argument("--real-dir", type=Path)
    ap.add_argument("--census", action="store_true")
    ap.add_argument(
        "--export",
        type=Path,
        help="write decimal mask and cofactor exponent, sorted by mask",
    )
    args = ap.parse_args()
    if args.census and args.real_dir is None:
        ap.error("--census requires --real-dir")
    receipt = read_data(RECEIPT)
    pencil = Pencil()
    if args.lookup is not None:
        e = fibre_log(args.lookup, pencil)
        if e is None:
            print("No individual logarithm follows from the tested one-step fibres.")
        else:
            print("Cofactor logarithm", e)
            if args.orders:
                _, flags = direct(
                    args.orders, [(args.lookup,)], e.to_bytes(WIDTH, "little")
                )
                index = gcd(e, COFACTOR)
                for j, pr in enumerate(PRIMES):
                    if flags[0] >> j & 1:
                        index *= pr
                print("Group index", index)
        return
    logs, sibling_log = derive(receipt, pencil)
    direct_checks(args.orders, pencil, receipt, logs, sibling_log)
    print(
        "Verified all 1508 derived quartic logs and the five primitive branch values.",
        flush=True,
    )
    if args.orders:
        print(
            "All 1508 original-field norm powers and prime-index tests passed.",
            flush=True,
        )
    terms = native_frontier(args.frontier, receipt) if args.frontier else None
    if args.census:
        census(pencil, receipt, args.real_dir, terms)
    if args.export:
        args.export.write_text("".join(f"{m} {logs[m]}\n" for m in sorted(logs)))


if __name__ == "__main__":
    main()
