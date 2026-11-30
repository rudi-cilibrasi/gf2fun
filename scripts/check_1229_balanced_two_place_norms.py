"""Verify eight two-place equations for taps (163,533,1066) at the primitive generator.

CPython 3.11, python-flint 0.9.0 and SymPy. --halves accepts the executable
compiled from check_1229_dyadic_quinary_sources.cpp. --poles accepts the
companion check_1229_balanced_norm_poles.cpp executable. Pass --individual
the individual.txt exported by check_1229_complete_real_secants.py to test the
entire 178,163-mask cofactor catalogue. The base and extension coordinates use
the common q=1024 binary-generator convention.
"""

import argparse
import json
import subprocess
from collections import Counter
from hashlib import file_digest, sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_factor_base_pairs import cofactor_products
from check_1229_three_place_quotients import field_product, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

RECEIPT = DATA / "degree-1229-balanced-two-place-norms.json"
TAPS = (163, 533, 1066)


def row_data(receipt, logs):
    with (DATA / "degree-1229-frobenius-models.json").open() as stream:
        (model,) = (v for v in json.load(stream) if v["q"] == 1024)
    field = polynomial(int(model["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    word = int(receipt["normal"], 16)
    root = polynomial(0)
    for j in range(1229):
        if word >> j & 1:
            root += period
        period = period * period % field
    require(
        tuple(receipt["taps"]) == TAPS
        and hex(mask_of(root)) == receipt["root_hex"]
        and modulus(1229, TAPS).compose_mod(root, field) == 0,
        "wrong sparse root or embedding",
    )
    require(
        all(root.pow_mod(GROUP // p, field) != 1 for p in PRIMES)
        and root.pow_mod(KNOWN, field) != 1,
        "sparse-root prime components",
    )
    g = polynomial(2)
    intercepts = [0]
    keys = set()
    profiles = Counter()
    for row in receipt["rows"]:
        e, j, k = row["odd_power"], row["j"], row["k"]
        require(
            e % 2 == 1 and 0 <= j < 1229 and k >= 0 and gcd(e, GROUP) == 1,
            "invalid root power",
        )
        low = dict(row["small"])
        high = {int(m, 16): v for m, v in row["places"]}
        degrees = sorted(m.bit_length() - 1 for m in high)
        require(
            len(high) == 2
            and degrees == row["degrees"]
            and all(v == 1 and irreducible(polynomial(m)) for m, v in high.items())
            and not (high.keys() & keys),
            "repeated or reducible high place",
        )
        keys.update(high)
        profiles[tuple(degrees)] += 1
        scalar = (sum(v * logs[m] for m, v in low.items()) - k) % GROUP
        require(
            scalar == int(row["full_prime_log"], 16)
            and gcd(scalar, GROUP) == 1
            and g.pow_mod(scalar, field)
            == field_product(low, field) * g.pow_mod((-k) % GROUP, field) % field,
            "wrong full numerical scalar",
        )
        power = root.pow_mod((e << j) % GROUP, field)
        literal = polynomial(1)
        for m, h in [*low.items(), *high.items()]:
            literal *= polynomial(m) ** h
        require(
            literal == power * g.pow_mod(k, field) % field
            and power == g.pow_mod(scalar, field) * field_product(high, field) % field,
            "incorrect literal polynomial or signed equation",
        )
        intercepts.append(scalar * pow(e << j, -1, GROUP) % GROUP)
    require(
        profiles == {(192, 1024): 4, (256, 960): 4}
        and all(gcd(x - y, GROUP) == 1 for x, y in combinations(intercepts, 2)),
        "degree profile or normalized multiplier separation",
    )
    return field, root


def branch_check(receipt, field, root, logs, backend):
    (row,) = (x for x in receipt["rows"] if x["odd_power"] == -27)
    parents = [int(m, 16) for m, h in row["places"]]
    require(
        row["j"] == 52
        and row["k"] == 7
        and row["small"] == [[3, 2], [0x2F, 1], [0x3B, 1]]
        and set(map(hex, parents)) == set(receipt["halves"]),
        "wrong distinguished branch",
    )
    scalar = int(row["full_prime_log"], 16)
    after = 1024 * (scalar + 608 * (logs[2] + 2 * logs[3])) % GROUP
    require(
        int(receipt["first_half_scalar"], 16) == after and gcd(after, GROUP) == 1,
        "nonprimitive first-half multiplier",
    )
    if backend:
        cmd = subprocess.run(
            [backend.resolve()],
            input="\n".join(map(str, [mask_of(field), *parents])) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        rows = {m: [] for m in parents}
        for line in cmd.stdout.splitlines():
            m, index, f, a, b = map(int, line.split())
            require(index == receipt["halves"][hex(m)]["line"], "wrong pencil index")
            rows[m].append((f, a, b))
        total = Counter()
        for m, terms in rows.items():
            order = (m.bit_length() - 1) // 2
            output = "".join(f"{f:x} {a} {b}\n" for f, a, b in sorted(terms)).encode()
            require(
                sha256(output).hexdigest() == receipt["halves"][hex(m)]["sha256"],
                "child masks",
            )
            profile = Counter((f.bit_length() - 1, a, b) for f, a, b in terms)
            expected = (
                {(480, 1, 0): 1025, (480, 0, 1): 4}
                if order == 480
                else {(128, 1, 0): 5, (128, 0, 1): 4, (640, 1, 0): 204}
            )
            require(
                profile == expected
                and all(irreducible(polynomial(f)) for f, a, b in terms),
                "relative degree or irreducibility of a child",
            )
            signed = {f: a - 1024 * b for f, a, b in terms}
            require(
                len(signed) == len(terms)
                and not (total.keys() & signed.keys())
                and polynomial(m).pow_mod(1024, field)
                == polynomial(10).pow_mod(1024 * order, field)
                * field_product(signed, field)
                % field,
                "binary norm pullback",
            )
            total.update(signed)
        require(
            len(total) == 1242
            and root.pow_mod((-27 << 62) % GROUP, field)
            == polynomial(2).pow_mod(after, field)
            * field_product(total, field)
            % field,
            "wrong complete expanded sparse-root equation",
        )
    return row, parents


def check_relative_norms(field, parents):
    """Evaluate both transformed prime norms directly at a nonbinary pole."""
    from check_1229_hermitian_descent import K, T, element, relative_factor

    def binary(value):
        return K([value >> j & 1 for j in range(value.bit_length())])

    mod = binary(mask_of(field))

    def norm(z):
        initial = z
        product = K.one()
        for _ in range(20):
            product = product * z % mod
            z = K([c * c for c in z.coeffs()])
        require(z == initial, "coefficient Frobenius did not close")
        return product

    u = element(2)
    inverse = (T + u).inverse_mod(mod)
    scale = norm(T + u)
    require(scale == binary(0x100009), "norm of the test pole")
    for mask, relative, multiplicity in zip(parents, [64, 48], [5, 1], strict=True):
        p = relative_factor(mask)
        translated = p.compose(T + u)
        transformed = K(list(reversed(translated.coeffs()))) * translated[0].inverse()
        require(
            transformed.degree() == relative and transformed.is_irreducible(),
            "transformed relative prime",
        )
        result = norm(transformed.compose_mod(inverse, mod))
        require(
            result * scale.pow_mod(relative, mod) % mod
            == binary(mask).pow_mod(multiplicity, mod),
            "incorrect literal relative norm or multiplicity",
        )
    print("Verified both literal norms at the degree-20 pole 0x100009.")


def normalized_targets(rows, selected, parents, field):
    x, y = map(polynomial, parents)
    g = polynomial(2)
    # Over k the coefficient norm of the degree-64 factor of P256 is P256^5.
    first = x.pow_mod(5, field)
    second_fifth = y.pow_mod(5, field)
    targets = [
        ("place1", first, 64),
        ("place2", y, 48),
        ("product", first * y % field, 112),
        ("ratio", first * y.xgcd(field)[1] % field, 16),
        ("weighted", first * second_fifth % field, 304),
        ("weighted-ratio", first * second_fifth.xgcd(field)[1] % field, -176),
        (
            "offset",
            g.pow_mod(-5 * int(selected["full_prime_log"], 16) % GROUP, field),
            304,
        ),
    ]
    for i, row in enumerate(rows):
        x, y = (polynomial(int(m, 16)) for m, h in row["places"])
        targets.extend(
            [
                (f"{i}p1", x, 1),
                (f"{i}p2", y, 1),
                (f"{i}prod", x * y % field, 1),
                (f"{i}ratio", x * y.xgcd(field)[1] % field, 1),
            ]
        )
    targets.append(("control", polynomial(7).pow_mod(1 << 19, field), 1))
    return [(label, v.pow_mod(pow(d, -1, GROUP), field)) for label, v, d in targets]


def pole_checks(receipt, selected, parents, field, logs, backend, catalogue):
    exponents = {m: e * (20 // (m.bit_length() - 1)) % GROUP for m, e in logs.items()}
    require(
        list(map(str, cofactor_products(list(exponents.values()))))
        == receipt["group_products"],
        "norm logarithm Vandermonde or opposite evaluations",
    )
    a = int(selected["full_prime_log"], 16)
    require(
        sorted(m for m, e in exponents.items() if gcd(5 * a + 304 * e, GROUP) != 1)
        == sorted(receipt["offset_failures"]),
        "full order of known multipliers",
    )
    if not backend:
        return
    args = [backend.resolve()]
    targets = normalized_targets(receipt["rows"], selected, parents, field)
    data = (
        " ".join(
            map(str, [mask_of(field), GROUP, COFACTOR, KNOWN, *PRIMES, len(targets)])
        )
        + "\n"
    )
    data += "".join(f"{name} {mask_of(v)}\n" for name, v in targets)
    if catalogue:
        info = json.loads((DATA / "degree-1229-complete-real-secants.json").read_text())
        with catalogue.open("rb") as inp:
            require(
                file_digest(inp, "sha256").hexdigest()
                == info["tables"]["individual"]["sha256"],
                "wrong numerical catalogue",
            )
    with TemporaryDirectory() as tmp:
        table = Path(tmp) / "poles"
        table.write_text("".join(f"{m} {e}\n" for m, e in sorted(exponents.items())))
        args.append(table)
        if catalogue:
            args.append(catalogue)
        run = subprocess.run(
            args, input=data, capture_output=True, text=True, check=True
        )
    fails = []
    hits = []
    for s in run.stdout.splitlines():
        fields = s.split()
        if fields[0] == "P":
            _, m, name, p = fields
            fails.append([int(m), name, int(p)])
        else:
            require(fields[0] == "H", "unrecognized native record")
            hits.append(fields[1:])
    require(
        sorted(fails) == receipt["finite_losses"]
        and len({r[0] for r in fails}) == 16
        and all(r[0].bit_length() == 21 for r in fails),
        "finite pole exclusions",
    )
    weighted_fails = {
        m
        for m, name, _ in fails
        if name in {"place1", "place2", "weighted", "weighted-ratio", "offset"}
    }
    require(len(weighted_fails) == 10, "weighted finite pole census")
    require(
        hits == ([["2", "7", "control", "1", "1210"]] if catalogue else []),
        "unexpected cofactor equality or missing planted conjugate",
    )
    print(
        "Exact known-prime pole exclusions: 16. All seven quantities are primitive for at least 52,394 pole classes."
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--relative-factors", action="store_true")
    p.add_argument("--halves", type=Path)
    p.add_argument("--poles", type=Path)
    p.add_argument("--individual", type=Path)
    args = p.parse_args()
    if args.individual and not args.poles:
        p.error("--individual requires --poles")
    receipt = json.loads(RECEIPT.read_text())
    logs = full_logarithms()
    field, root = row_data(receipt, logs)
    selected, parents = branch_check(receipt, field, root, logs, args.halves)
    if args.relative_factors:
        check_relative_norms(field, parents)
    pole_checks(receipt, selected, parents, field, logs, args.poles, args.individual)
    print(
        "Verified eight literal two-place root equations and all primitive numerical offsets."
    )


if __name__ == "__main__":
    main()
