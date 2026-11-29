"""Reconstruct decomposable pencils on actual quintics of the degree-300 Seroussi equation."""

import argparse
import gzip
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_1229_dyadic import native_rows
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import (
    H0,
    H1,
    K,
    Q,
    T,
    coefficient_norm,
    element,
    pencil,
    product,
    scalar_groups,
)
from check_1229_quintic_quadratic_frontier import cubic_row
from check_1229_quintic_terminal_logs import verify as verify_terminal_logs
from check_1229_seroussi_cubic_halves import encode
from check_1229_seroussi_cubic_pencil import expansion
from check_1229_seroussi_quartic_halves import signed_identity
from check_1229_seroussi_quintic_pencil import factor_norm, require
from check_1229_split_cubic_sources import ARCHIVE as UPSTREAM, substitute
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

WITNESS = DATA / "degree-1229-decomposed-quintics.json.gz"


def parent_terms(model, backend, exported):
    reference = json.loads(UPSTREAM.read_text())["complete"]
    if exported:
        text = exported.read_text()
        rows = {int(m, 16): int(e) for m, e in (l.split() for l in text.splitlines())}
    else:
        prior = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())
        cert = dict(prior, a=reference["a"], b=reference["b"])
        signed, _, _ = expansion(cert, polynomial(model), split_source_profile=reference["compact_degrees"])
        rows = substitute(signed, reference["halving_indices"], model, backend, int(prior["child"], 16))
        text = encode(rows)
    require(hashlib.sha256(text.encode()).hexdigest() == reference["signed_sha256"], "wrong input equation")
    return rows


def bar(f):
    return K([v.frobenius(10) for v in f.coeffs()])


def homogeneous(f, a, b, d):
    return sum((v * a**i * b ** (d - i) for i, v in enumerate(f.coeffs()) if v), K.zero())


def get_polynomial(row, key):
    return K([element(c) for c in row[key]])


def source_and_compact(row):
    if row["type"] == "additive":
        a, b = (get_polynomial(row, k) for k in ("a", "b"))
        require(
            b.is_one() and a.degree() == 16 and all(a[i].is_zero() for i in range(1, 17) if i & (i - 1)),
            "invalid additive polynomial",
        )
        members = [b, *(a + s * b for s in scalar_groups()[1])]
        return (
            members,
            a**Q * b + b**Q * a,
            homogeneous(a, H0, H1, 16) * bar(b) + homogeneous(b, H0, H1, 16) * bar(a),
            16,
        )
    require(row["type"] == "composite", "unknown pencil type")
    h = [[element(c) for c in line] for line in row["matrix"]]
    require(
        len(h) == 3
        and all(len(line) == 3 for line in h)
        and all(h[i][j] == h[j][i].frobenius(10) for i in range(3) for j in range(3)),
        "incorrect Hermitian matrix",
    )
    n, d = (get_polynomial(row, k) for k in ("n", "d"))
    require(n.gcd(d).is_one() and max(n.degree(), d.degree()) == 2, "invalid quadratic inner map")
    pieces = pencil(h)
    source = sum((h[i][j] * T ** (i + Q * j) for i in range(3) for j in range(3)), K.zero())
    require(product(pieces).monic() == source.monic(), "outer quadratic pencil fails")
    members = [homogeneous(g, n, d, 2) for g in pieces]
    left = homogeneous(n, H0, H1, 2), homogeneous(d, H0, H1, 2)

    def evaluate(a, b, c, e):
        return sum(
            (h[i][j] * a**i * b ** (2 - i) * c**j * e ** (2 - j) for i in range(3) for j in range(3)),
            K.zero(),
        )

    return members, evaluate(n, d, n**Q, d**Q), evaluate(*left, bar(n), bar(d)), 4


def build(row, field):
    target = int(row["mask"], 16)
    p = get_polynomial(row, "quintic")
    require(
        p.degree() == 5 and p.is_irreducible() and mask_of(coefficient_norm(p)) == target,
        "incorrect quintic",
    )
    members, s, j, degree = source_and_compact(row)
    require(len(members) == Q + 1 and product(members).monic() == s.monic(), "source product mismatch")
    rest, rem = divmod(j, p)
    require(rem.is_zero() and not (rest % p).is_zero(), "target compact multiplicity differs")
    expected = sorted(f.degree() for f, e in rest.factor()[1] for _ in range(e))
    require(expected == row["compact"], "wrong compact degrees")
    terms = Counter({2: 20 * degree * Q, 3: 40 * degree * Q})
    degrees = Counter()
    for member in members:
        for f, e in member.factor()[1]:
            degrees[f.degree()] += e
            require(f.degree() & (f.degree() - 1) == 0, "non-dyadic source factor")
            for m, k in factor_norm(f).items():
                terms[m] += e * k
    for f, e in rest.factor()[1]:
        for m, k in factor_norm(f).items():
            terms[m] -= Q * e * k
    result = {m: e for m, e in terms.items() if e}
    require(target not in result, "target recurs")
    signed_identity(target, result, field, power=Q)
    require(
        hashlib.sha256(decimal(result).encode()).hexdigest() == row["sha256"], "incorrect signed pencil"
    )
    return result, dict(sorted(degrees.items()))


def decimal(terms):
    return "".join(f"{m} {e}\n" for m, e in sorted(terms.items()) if e)


def halve(terms, degree, indices, model, backend, jobs):
    parents = sorted(m for m in terms if m.bit_length() - 1 == degree)
    require(len(parents) == len(indices) and parents, "incorrect halving index list")
    d = degree // 2
    targets = set(parents)
    result = Counter({p: Q * e for p, e in terms.items() if p not in targets})
    lines = list(zip(parents, indices, strict=True))
    for i in indices:
        require(type(i) is int and i > 0, "invalid line index")

    def batch(pairs):
        return native_rows(backend, "expand-lines", model, pairs)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for rows in pool.map(batch, (lines[start : start + 16] for start in range(0, len(lines), 16))):
            counts = {}
            for p, c, left, right in rows:
                cd = c.bit_length() - 1
                require(
                    p in targets and cd > 0 and d % cd == 0 and min(left, right) >= 0 and left + right,
                    "invalid halving child",
                )
                a, b = counts.get(p, (0, 0))
                counts[p] = (a + left * cd, b + right * cd)
                result[c] += terms[p] * (left - Q * right)
            for p, (a, b) in counts.items():
                require(
                    a in (d * Q, d * (Q + 1)) and b % d == 0 and 0 <= b <= 4 * d,
                    "incomplete halving pencil",
                )
                targets.remove(p)
                result[2] += d * Q * terms[p]
                result[3] += 2 * d * Q * terms[p]
    require(not targets, "missing halving parents")
    return {m: e for m, e in result.items() if e}


def combine(original, reductions, model, known):
    depth = max(power for power, _ in reductions.values())
    require(all(e % Q == 0 for e in original.values()), "upstream equation has no common Frobenius")
    merged = Counter({m: (e // Q) * Q**depth for m, e in original.items() if m not in reductions})
    for target, (power, terms) in reductions.items():
        weight = (original[target] // Q) * Q ** (depth - power)
        for m, e in terms.items():
            merged[m] += weight * e
    merged = {m: e for m, e in merged.items() if e}
    parent = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())["child"]
    signed_identity(int(parent, 16), merged, polynomial(model), power=Q ** (depth + 1))
    digest = hashlib.sha256(decimal(merged).encode()).hexdigest()
    unknown = Counter(m.bit_length() - 1 for m in merged if m not in known)
    print(f"Combined q^{depth + 1} equation: {len(merged)-sum(unknown.values())} known, "
          f"remaining {dict(sorted(unknown.items()))}, SHA-256 {digest}.", flush=True)
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--backend", required=True, type=Path, help="compiled scripts/degree_1229_dyadic.cpp"
    )
    parser.add_argument(
        "--source", type=Path, help="use the complete.txt export from check_1229_split_cubic_sources.py"
    )
    parser.add_argument(
        "--quadratics", action="store_true", help="expand the archived dyadic stages to relative degree two"
    )
    parser.add_argument("--rank-backend", type=Path, help="compiled scripts/check_1229_quintic_quadratic_ranks.cpp")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--export", type=Path, help="directory for decimal mask and signed exponent files")
    args = parser.parse_args()
    require(args.jobs > 0, "invalid worker count")
    model, logs = read_table()
    field = polynomial(model)
    original = parent_terms(model, args.backend, args.source)
    parents = {p for p in original if p.bit_length() == 101}
    require(len(parents) == 5139, "incorrect quintic input census")
    if args.rank_backend:
        output = subprocess.run(
            [str(args.rank_backend.resolve())],
            input="".join(f"{p}\n" for p in sorted(parents)),
            text=True, capture_output=True, check=True,
        ).stdout.splitlines()
        ranks = [tuple(map(int, line.split())) for line in output]
        require(ranks == [(p, 9) for p in sorted(parents)], "incorrect Hermitian ranks")
        print("Verified rank nine on all 5,139 quadratic-source divisibility maps.", flush=True)
    with gzip.open(WITNESS, "rt") as stream:
        records = json.load(stream)
    combined = {}
    known = set(logs)
    for row in records:
        target = int(row["mask"], 16)
        require(
            original.get(target) == row["input_exponent"] and row["input_exponent"] != 0,
            "wrong input occurrence",
        )
        terms, profile = build(row, field)
        power = 1
        if row.get("cubics"):
            final = Counter({m: Q * e for m, e in terms.items()})
            for mhex, entries in row["cubics"]:
                m = int(mhex, 16)
                _, children = cubic_row((m, entries, model))
                v = final.pop(m)
                require(v and v % Q == 0, "incorrect signed cubic multiplicity")
                for c, e in children.items():
                    final[c] += (v // Q) * e
            terms = {m: e for m, e in final.items() if e}
            power += 1
            signed_identity(target, terms, field, power=Q**power)
            require(
                hashlib.sha256(decimal(terms).encode()).hexdigest() == row["cubic_sha256"],
                "incorrect cubic expansion",
            )
        if args.quadratics and row.get("halves"):
            for d, indices in row["halves"]:
                terms = halve(terms, d, indices, model, args.backend, args.jobs)
                power += 1
                signed_identity(target, terms, field, power=Q**power)
            require(
                hashlib.sha256(decimal(terms).encode()).hexdigest() == row["final_sha256"],
                "wrong final expansion",
            )
            if row.get("terminal"):
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "frontier.txt"
                    path.write_text(decimal(terms))
                    verify_terminal_logs(path, {row["final_sha256"]: row["terminal"]})
                known.update(int(m, 16) for m in row["terminal"]["catalogue_hits"])
            combined[target] = (power, terms)
        remaining = Counter(m.bit_length() - 1 for m in terms if m not in logs)
        print(
            f"{target:#x} at q^{power}, source {profile}, known {len(terms) - sum(remaining.values())}, remaining {dict(sorted(remaining.items()))}",
            flush=True,
        )
        if args.export:
            args.export.mkdir(exist_ok=True, parents=True)
            (args.export / f"{target:x}.txt").write_text(decimal(terms))

    if combined:
        combine(original, combined, model, known)


if __name__ == "__main__":
    main()
