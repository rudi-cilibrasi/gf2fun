"""Reconstruct the mixed Seroussi quintic pencil and its complete quadratic frontier."""

import argparse
import gzip
import hashlib
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from math import gcd

from check_1229_dyadic import native_rows
from check_1229_hermitian_descent import H0, H1, K, Q, T, coefficient_norm, element, pencil, product
from check_1229_quintic_quadratic_frontier import cubic_row
from check_1229_seroussi_quartic_halves import signed_identity
from check_1229_seroussi_quintic_pencil import (
    ARCHIVE,
    factor_norm,
    require,
    verify_hermitian_space,
    verify_parent,
)
from check_1229_factor_base_orders import read_table
from check_factor_base import DATA, polynomial
from check_degree_1229 import GROUP, COFACTOR, PRIMES
from check_1229_quintic_terminal_logs import verify as verify_logs
from period_coordinate import mask_of

WITNESS = DATA / "degree-1229-quintic-mixed-frontier.json.gz"
OPTIMUM = DATA / "degree-1229-quintic-mixed-support-minimum.json.gz"


def serialize(terms):
    return "".join(f"{p} {e}\n" for p, e in sorted(terms.items()) if e)


def digest(terms):
    return hashlib.sha256(serialize(terms).encode()).hexdigest()


def initial(record, target, field):
    p = K([element(c) for c in target["quintic"]])
    mask = int(target["binary_target"], 16)
    require(
        p.is_irreducible() and p.degree() == 5 and mask_of(coefficient_norm(p)) == mask,
        "quintic norm differs",
    )
    h = [[element(c) for c in line] for line in record["matrix"]]
    require(all(h[i][j] == h[j][i] ** Q for i in range(4) for j in range(4)), "not Hermitian")
    verify_hermitian_space(p, h)
    compact = sum((H0**i * H1 ** (3 - i) * K(line) for i, line in enumerate(h)), K.zero())
    rest, rem = divmod(compact, p)
    degrees = sorted(f.degree() for f, e in rest.factor()[1] for _ in range(e))
    require(rem.is_zero() and degrees == record["compact"], "compact degrees differ")
    source = sum((v * T ** (i + Q * j) for i, line in enumerate(h) for j, v in enumerate(line)), K.zero())
    members = pencil(h)
    require(len(members) == Q + 1 and product(members).monic() == source.monic(), "source pencil differs")
    terms = Counter({2: 60 * Q, 3: 120 * Q})
    for f in members:
        terms.update(factor_norm(f))
    terms.subtract({c: Q * e for c, e in factor_norm(rest).items()})
    terms = {c: e for c, e in terms.items() if e}
    require(mask not in terms and digest(terms) == record["sha256"], "initial coefficients differ")
    signed_identity(mask, terms, field, power=Q)
    return terms


def quartic(p, index, backend, model):
    field = polynomial(model)
    rows = native_rows(backend, "expand-lines", model, [(p, index)])
    terms = Counter({2: 40 * Q, 3: 80 * Q})
    source = residual = 0
    seen = set()
    for mask, child, s, r in rows:
        degree = child.bit_length() - 1
        require(
            mask == p
            and child not in seen
            and degree > 0
            and 40 % degree == 0
            and min(s, r) >= 0
            and s + r,
            "incorrect quartic row",
        )
        seen.add(child)
        source += degree * s
        residual += degree * r
        terms[child] += s - Q * r
    require(
        source in (40 * Q, 40 * (Q + 1)) and 0 <= residual <= 160 and residual % 40 == 0,
        "incorrect quartic degrees",
    )
    signed_identity(p, terms, field, power=Q)
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--export", type=Path)
    parser.add_argument(
        "--support-minimum",
        action="store_true",
        help="use the cubic matrices attaining minimum signed support after catalogue substitution",
    )
    parser.add_argument(
        "--audit-minima",
        action="store_true",
        help="enumerate every admissible subsequent cubic pencil (requires numpy)",
    )

    args = parser.parse_args()
    require(args.jobs >= 1, "expected at least one worker")
    target = json.loads(ARCHIVE.read_text())
    mask = int(target["binary_target"], 16)
    verify_parent(mask, int(target["source_root"], 16))
    model, logs = read_table()
    field = polynomial(model)
    with gzip.open(WITNESS, "rt") as stream:
        archive = json.load(stream)
    for key in ("without_quartic", "with_quartic"):
        row = archive[key]
        terms = initial(row, target, field)
        print(key, Counter(p.bit_length() - 1 for p in terms if p not in logs), flush=True)
    cubics = sorted(p for p in terms if p.bit_length() == 61)
    fourth = [p for p in terms if p.bit_length() == 81]
    matrices = archive["hermitian"]
    require(len(cubics) == len(matrices) == 313 and len(fourth) == 1, "incorrect incoming degrees")
    if args.audit_minima:
        from check_1229_quadratic_source_counts import audit

        jobs = zip(cubics, matrices, archive["quadratic_counts"], strict=True)
        with ProcessPoolExecutor(max_workers=args.jobs) as workers:
            counts = list(workers.map(audit, jobs))
        require(
            sum(map(len, counts)) == 2377 and sum(map(min, counts)) == 153849, "quadratic minima differ"
        )
        print("Verified 2,377 admissible matrices and the sum 153,849 of separate minima.", flush=True)
    if args.support_minimum:
        with gzip.open(OPTIMUM, "rt") as stream:
            archive = json.load(stream)
        matrices = archive["hermitian"]
    require(len(matrices) == len(cubics) and archive["quartic_indices"] == [31], "wrong final pencils")
    final = Counter({p: Q * e for p, e in terms.items()})

    def insert(p, children):
        e = final.pop(p)
        quotient, r = divmod(e, Q)
        require(not r, "invalid original exponent")
        for child, v in children.items():
            final[child] += quotient * v

    insert(fourth[0], quartic(fourth[0], archive["quartic_indices"][0], args.backend, model))
    params = ((p, h, model) for p, h in zip(cubics, matrices, strict=True))
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        for p, children in workers.map(cubic_row, params):
            insert(p, children)
    final = {p: e for p, e in final.items() if e}
    signed_identity(mask, final, field)
    require(digest(final) == archive["signed_sha256"], "final digest differs")
    print("Final", len(final), Counter(p.bit_length() - 1 for p in final if p not in logs), digest(final))
    with TemporaryDirectory() as tmp:
        output = args.export or Path(tmp) / "frontier.txt"
        output.write_text(serialize(final))
        receipt = archive["terminal"]
        require(receipt["frontier_sha256"] == digest(final), "log receipt belongs to a different equation")
        unknown, log, value, field = verify_logs(output, {digest(final): receipt})
        require(
            len(unknown) == (156408 if args.support_minimum else 156415)
            and gcd(log, COFACTOR) == 1
            and all(value.pow_mod(GROUP // p, field) != 1 for p in PRIMES),
            "known product order differs",
        )
        print(
            f"The product of the {len(final) - len(unknown):,} known factors, with their signed exponents, has full order."
        )


if __name__ == "__main__":
    main()
