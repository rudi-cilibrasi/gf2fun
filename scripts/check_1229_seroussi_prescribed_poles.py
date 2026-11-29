"""Replay prescribed numerical poles on the complete Seroussi split-source branch.

Build check_1229_seroussi_prescribed_poles.cpp and degree_1229_dyadic.cpp with
a C++17 compiler and -lntl. The optional --signed file is the complete.txt
export of check_1229_split_cubic_sources.py and is checked against its digest.
"""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess

from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_seroussi_cubic_halves import encode
from check_1229_seroussi_cubic_pencil import expansion
from check_1229_sieved_quotients import require
from check_1229_split_cubic_sources import substitute
from check_degree_1229 import COFACTOR, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


Q = 1024
ARCHIVE = DATA / "degree-1229-seroussi-prescribed-poles.json"


def branch_targets(prior, model, signed, dyadic):
    branch = json.loads((DATA / "degree-1229-split-cubic-sources.json").read_text())["complete"]
    if signed is not None:
        content = signed.read_bytes()
    else:
        cert = dict(prior, a=branch["a"], b=branch["b"])
        initial, _, _ = expansion(cert, polynomial(model), split_source_profile=branch["compact_degrees"])
        final = substitute(initial, branch["halving_indices"], model, dyadic, int(prior["child"], 16))
        content = encode(final).encode()
    require(hashlib.sha256(content).hexdigest() == branch["signed_sha256"], "incorrect signed branch")
    signed_terms = {int(p, 16): int(e) for p, e in (line.split() for line in content.splitlines())}
    targets = {p for p, e in signed_terms.items() if e and p.bit_length() == 101}
    require(len(targets) == 5139, "unexpected split-source branch size")
    return targets


def check_tangencies(backend, targets):
    for mask in targets:
        translated = 0
        for degree in reversed(range(mask.bit_length())):
            translated = (translated << 1) ^ translated ^ ((mask >> degree) & 1)
        require(translated != int(f"{translated:b}"[::-1], 2), "self-reciprocal translated target")
    request = "\n".join(map(str, sorted(targets)))+"\n"
    run = subprocess.run([backend, "--tangencies"], input=request, text=True, stdout=subprocess.PIPE, check=True)
    lines = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    require(lines == [(5139, 5133, 0, 0, 0, 0), (6, 0, 0, 0), (0, 1712), (1, 2574), (3, 853)],
            "incorrect exceptional compact-cofactor census")
    # A degree-100 control outside the Seroussi branch has a repeated target
    # and an admissible singular compact pencil. The rational compact point is zero.
    control = 0x1eac8c0cf288f723d7eec81019
    require(control not in targets, "control is a branch target")
    run = subprocess.run([backend, "--tangencies"], input=f"{control}\n", text=True,
                         stdout=subprocess.PIPE, check=True)
    planted = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    require(planted == [(1, 3, 1, 0, 1, 1), (0, 0, 1, 0), (3, 1)], "failed singular-pencil control")
    print("All admissible compact residuals are squarefree quartics disjoint from their target."
          " Every source and compact point of a completely split halving has relative degree five.")


def check_pencils(backend, model, constants, rows):
    lines = [f"{model} {constants}", *(" ".join(map(str, row)) for row in rows)]
    proc = subprocess.run([backend], input="\n".join(lines)+"\n", text=True, stdout=subprocess.PIPE, check=True)
    edges = [{} for row in rows]
    for line in proc.stdout.splitlines():
        i, mask, s, c = map(int, line.split())
        require(0 <= i < len(rows) and mask not in edges[i] and mask.bit_length() == 51,
                "duplicate edge or incorrect degree")
        edges[i][mask] = (s, c)
    for i, terms in enumerate(edges):
        require(Counter(terms.values()) == {(1, 0): 1025, (0, 1): 4} and terms[rows[i][2]] == (1, 0),
                "wrong prescribed-pole factor counts")
    require(len({frozenset(e.items()) for e in edges}) == len(rows), "duplicate signed equation")
    return edges


def check_orders(backend, model, logarithms, jobs):
    header = " ".join(map(str, (model, KNOWN, COFACTOR, *PRIMES)))
    lines = [header]
    for factors in jobs:
        exponent = sum(logarithms[p]*w for p, w in factors) % COFACTOR
        lines.append(f"{exponent} {len(factors)} " + " ".join(f"{p} {w}" for p, w in factors))
    proc = subprocess.run([backend, "--orders"], input="\n".join(lines)+"\n", text=True,
                          stdout=subprocess.PIPE, check=True)
    indices = [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]
    require([i for i, _ in indices] == list(range(len(jobs))), "incomplete order replay")
    return [index for _, index in indices]


def sieve_request(constants, targets, rows, known, edges, individual_logs):
    real = json.loads((DATA / "degree-1229-real-projective-log-census.json").read_text())
    log_data = individual_logs.read_bytes()
    require(hashlib.sha256(log_data).hexdigest() == real["single_logs_sha256"],
            "incorrect real-projective catalogue")
    numerical = dict(tuple(map(int, line.split())) for line in log_data.splitlines())
    half_degrees = (25, 50)
    old = {p for p in fixed_masks() if p.bit_length()-1 in half_degrees}
    new = {p for p in numerical if p.bit_length()-1 in half_degrees}
    pole_masks = old | new
    require((len(old), len(new), len(pole_masks)) == (208, 21088, 21130) and
            all(p not in old and numerical[p] == e for p, e in known.items()),
            "incorrect fixed and real-projective pole catalogues")
    for row, terms in zip(rows, edges, strict=True):
        require(pole_masks.intersection(terms) == {row[2]}, "unexpected second numerical term")
    header = f"{constants} {len(targets)} {len(pole_masks)}"
    return "\n".join([header, *map(str, sorted(targets)), *map(str, sorted(pole_masks))])+"\n"


def verify_sieve(output, rows):
    hits = []
    totals = []
    for line in output.splitlines():
        tag, *values = line.split()
        if tag == "H":
            hits.append(tuple(map(int, values)))
        elif tag == "T":
            totals.append(tuple(map(int, values)))
        else:
            raise ValueError("unexpected exhaustive sieve record")
    require(totals == [(5139, 21130, 1055150, 5422415850, 5301419, 5192, 215)]
            and Counter(hits) == Counter((p, mask) for p, a, mask, u in rows),
            "exhaustive sieve differs from the recorded witness pairs")
    print("All 5,422,415,850 target–pole pairs reproduced, including the 215 split pencils.")


def replay(args):
    archive = json.loads(ARCHIVE.read_text())
    prior = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())
    require(archive["branch"] == "complete" and archive["row_columns"] ==
            ["parent", "alpha", "pole_mask", "pole_element"], "incorrect witness schema")
    constants = int(prior["field_modulus"], 16)
    model, base = read_table()
    targets = branch_targets(prior, model, args.signed, args.dyadic)
    rows = [tuple(int(x, 16) for x in row) for row in archive["rows"]]
    grouped = defaultdict(list)
    for parent, alpha, pole, u in rows:
        require(parent in targets and pole.bit_length() == 51 and
                0 < alpha < 2**100 and 0 < u < 2**100, "invalid coordinate or branch member")
        grouped[parent].append(pole)
    require(len(set(rows)) == len(rows) == 215 and Counter(map(len, grouped.values())) == {1: 205, 2: 5},
            "incorrect prescribed-pole multiplicities")
    known = {int(p, 16): int(e) for p, e in archive["pole_logs"].items()}
    require(len(known) == 214 and known.keys() == {row[2] for row in rows} and
            all(0 <= e < COFACTOR for e in known.values()), "incorrect prescribed numerical poles")
    backend = args.backend.resolve()
    check_tangencies(backend, targets)
    edges = check_pencils(backend, model, constants, rows)
    for row, terms in zip(rows, edges, strict=True):
        require(terms.keys() & known.keys() == {row[2]}, "second selected pole in one pencil")
    private = [mask for row, terms in zip(rows, edges, strict=True) for mask in terms if mask != row[2]]
    require(len(private) == len(set(private)) == 215*1028 and known.keys().isdisjoint(private),
            "unexpected intersection among the residual factor products")
    if args.sieve is not None:
        require(args.individual_logs is not None, "the exhaustive sieve needs the individual logarithm export")
        request = sieve_request(constants, targets, rows, known, edges, args.individual_logs)
        result = subprocess.run([args.sieve.resolve()], input=request, text=True, stdout=subprocess.PIPE, check=True)
        verify_sieve(result.stdout, rows)
    if args.export is not None:
        with args.export.open("w") as out:
            for (p, _, u, _), terms in zip(rows, edges, strict=True):
                for mask, (s, c) in sorted(terms.items()):
                    print(p, u, mask, s, c, file=out)
    # H1(g) = g*(g+1)^2.  The known factor in each equation is H1^(50q)*U(g).
    logs = {**known, 2: base[2], 3: base[3]}
    poles = sorted(known)
    pairs = [pair for pair in grouped.values() if len(pair) == 2]
    jobs = [[(u, 1)] for u in poles]
    jobs.extend([[(2, 50*Q), (3, 100*Q), (u, 1)] for u in poles])
    jobs.extend([[(a, 1), (b, -1)] for a, b in pairs])
    orders = check_orders(backend, model, logs, jobs)
    singles = Counter(orders[:len(poles)])
    multipliers = Counter(orders[len(poles):2*len(poles)])
    ratios = Counter(orders[2*len(poles):])
    observed = [dict(sorted(x.items())) for x in [singles, multipliers, ratios]]
    expected = [{int(k): v for k, v in d.items()} for d in archive["index_counts"]]
    require(observed == expected == [{1: 214}, {1: 214}, {1: 5}], "incorrect exact multiplicative indices")
    print(f"{len(rows)} different signed halvings, {len(grouped)} genuine degree-100 parents, "
          f"{len(poles)} numerical degree-50 poles.")
    print(f"Indices of pole values {dict(singles)}, known multipliers {dict(multipliers)}, "
          f"same-parent residual-product ratios {dict(ratios)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", required=True, type=Path, help="compiled prescribed-pole C++ verifier")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--signed", type=Path, help="digest-checked complete.txt from the split-source verifier")
    group.add_argument("--dyadic", type=Path, help="compiled degree_1229_dyadic.cpp to regenerate the branch")
    parser.add_argument("--export", type=Path, help="write decimal parent, pole mask, factor, source, residual rows")
    parser.add_argument("--sieve", type=Path, help="also run compiled sieve_1229_seroussi_prescribed_poles.cpp")
    parser.add_argument("--individual-logs", type=Path, help="individual-logs.txt from the real-projective verifier")
    replay(parser.parse_args())
