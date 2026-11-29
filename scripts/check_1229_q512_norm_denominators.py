"""Verify both degree-72 denominator descents and their terminal logarithms.

The first executable is check_1229_q512_norm_root_descent.cpp and the second
is check_1229_q512_terminal_quadratics.cpp, both compiled with NTL.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

from check_1229_q256_quintic_models import model_field
from check_1229_q512_norm_root_descent import Q, degree, packed, replay_branch, require, unpack
from check_1229_quartic_norm_logs import read_norm_logs
from check_1229_quaternary_fibre_logs import (
    C, RECEIPT, catalogue, degree as mask_degree, run_backend, solve, unpack_factors,
)
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def read_archive(name):
    with gzip.open(DATA / f"degree-1229-q512-norm-{name}.json.gz", "rt") as source:
        return json.load(source)


def line(values):
    return " ".join(map(str, values)) + "\n"


def coefficient_pair(mask):
    positions = range((mask.bit_length()+1)//2)
    return tuple(sum(((mask >> (2*i + bit)) & 1) << i for i in positions) for bit in (0,1))


def projected_closure(backend, jobs, targets, companions, terminal):
    """Try every projected source of a degree that can yield one of these places."""
    prior = json.loads(RECEIPT.read_text())
    logs, _ = catalogue(prior, backend.resolve(), jobs)
    terminal = {packed(p): e % C for p,e in terminal.items()}
    target_masks = {packed(p) for p in targets}
    companion_masks = {packed(p) for p in companions}
    require(not (companion_masks & logs.keys()), "a companion already has a projected exponent")
    require((target_masks & logs.keys()) == {0x17a8c59eb5}, "incorrect overlap with earlier projected exponents")
    require(all(k not in logs or logs[k] == e for k,e in terminal.items()), "projection mismatch")
    logs.update(terminal)
    initial = set(logs)
    processed = set()
    equations = []
    pole = logs[4]+logs[5]
    inverse = pow(Q,-1,C)
    while True:
        # Degrees 1,3,9 are included in the initial exhaustive pullback catalogue.
        sources = {k for k in logs if mask_degree(k) in (2,6,18,27)} - processed
        if not sources:
            break
        processed.update(sources)
        rows = run_backend(backend.resolve(), "pullbacks", "".join(f"{k}\n" for k in sorted(sources)), jobs)
        seen = set()
        for row in rows:
            k, *entries = map(int, row.split())
            require(k in sources and k not in seen, "unexpected projected source")
            seen.add(k)
            equations.append(((inverse*logs[k]+mask_degree(k)*pole) % C, unpack_factors(entries)))
        require(seen == sources, "missing projected pullbacks")
        solve(equations, logs, C)
    additional = set(logs) - initial
    require(len(processed) == 17181 and len(additional) == 4373, "incomplete projected pullback closure")
    require(not ((target_masks | companion_masks) & additional), "pullback closure yielded a further exponent")
    print(f"Projected pullback closure checked {len(processed):,} sources and {len(additional):,} "
          f"additional single-place exponents against all targets and companions.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("screen", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--pullbacks", type=Path, help="also check the extended projected catalogue with "
                        "the executable built from check_1229_quaternary_fibre_logs.cpp")
    args = parser.parse_args()
    require(args.jobs > 0, "worker count must be positive")
    backend, screen = args.backend.resolve(), args.screen.resolve()
    primary = read_archive("root-descent")
    second = read_archive("denominators")
    f, omega = model_field(669, 20, q=Q)
    logs = read_norm_logs(9)

    def norm(pair):
        u, v = pair
        element = (polynomial(u) + omega * polynomial(v)) % f
        return element * element.pow_mod(1 << N, f) % f

    anchor = norm((2, 0))
    h_log = (logs[4] + logs[5]) % GROUP
    require(anchor.pow_mod(h_log, f) == norm((6, 0)), "incorrect pole logarithm")

    def run(exe, modes, data):
        return subprocess.check_output([exe, *modes], input=data, text=True)

    def expansion(values, mode=()):
        output = run(backend, mode, line(values))
        return [tuple(map(int, record.split())) for record in output.splitlines()]

    all_terminals = set()
    all_companions = set()
    terminal_exponents = {}
    for first in primary["records"]:
        name = first["name"]
        data = second[name]
        bottom, = [unpack((a,b)) for d, m, a, b in first["denominator_factors"] if (d,m) == (72,1)]
        lower = replay_branch(backend, bottom, first["denominator_choices"][0])
        upper = replay_branch(backend, unpack(first["numerator"]), first["numerator_choices"][0])
        high_rows = [unpack(row) for row in data["numerator_matrices"]]
        require(len(high_rows) == 516 and {r[:2] for r in high_rows} == upper.keys(), "wrong numerator parents")
        low_rows = [(*unpack(row[:2]), row[2], *unpack(row[3:])) for row in data["denominator_matrices"]]
        require(len(low_rows) == 516 and {(u,v): e for u,v,e,*m in low_rows} == lower, "wrong denominator parents")
        aggregate = Counter()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            parts = [high_rows[i::args.jobs] for i in range(min(args.jobs, len(high_rows)))]
            for chunk, total in zip(parts, pool.map(lambda rows: run(backend, ["--compact"],
                                      "".join(map(line, rows))), parts)):
                require(int(total) == len(chunk), "missing numerator verification")
            batches = pool.map(lambda row: expansion((*row[:2], *row[3:])), low_rows)
            for (_, _, outer, *_), rows in zip(low_rows, batches):
                require(Counter(r[0] for r in rows) == {1: 513, -1: 3}, "wrong denominator branch size")
                for side, m, u, v in rows:
                    require(m*degree((u,v)) == 18, "wrong terminal orbit")
                    aggregate[u,v] += outer * m * (1 if side == 1 else -Q)
        aggregate = {k: e for k, e in sorted(aggregate.items()) if e}
        encoded = "".join(line((*k,e)) for k,e in aggregate.items())
        require(len(aggregate) == data["distinct"] and hashlib.sha256(encoded.encode()).hexdigest()
                == data["aggregate_sha256"], "denominator product digest mismatch")

        quadratics = [k for k in aggregate if degree(k) == 18]
        candidates = run(screen, ["--all"], "".join(map(line, quadratics))).splitlines()
        all_terminals.update(quadratics)
        companions = []
        counts = Counter()
        observed = set()
        for row in candidates:
            family, *words = row.split()
            if len(words) == 9:
                a,b,c,m,r,nu,nv,u,v = map(int,words)
                require(r in (2,3), "incorrect companion degree")
                counts[r] += 1
                companions.append(row + "\n")
                all_companions.add((nu,nv))
                continue
            a,b,c,m,u,v = map(int, words)
            observed.add((u,v,family,a,b,c,m))
        require([counts[2], counts[3]] == data["companion_degree_counts"] and
                hashlib.sha256("".join(companions).encode()).hexdigest() == data["companion_rows_sha256"],
                "incorrect nonlinear companions")
        isolated = unpack(data["isolated"])
        require(aggregate.get(isolated) == 1 and run(screen, ["--isolated"], line(isolated)) == line(isolated),
                "claimed obstruction has a projective row or a different aggregate exponent")
        scalars = {unpack((a,b)): int(e) for a,b,e in data["scalar_terms"]}
        require(scalars.keys() == set(aggregate) - set(quadratics), "missing lower-degree scalar")
        for k,e in scalars.items():
            require(e == logs[packed(k)] and anchor.pow_mod(e,f) == norm(k), "incorrect scalar logarithm")
        known = scalars.copy()
        for u,v,family,a,b,c,multiplicity,exponent,matrix in data["terminal"]:
            u,v,a,b,c = unpack((u,v,a,b,c))
            key = (u,v,family,a,b,c,multiplicity)
            require(key in observed and (u,v) not in known, "incorrect terminal selection")
            observed.remove(key)
            values = (u,v,a) if family == "V" else (u,v,*unpack(matrix))
            rows = expansion(values, ("--vertical",) if family == "V" else ())
            total = 9*Q*h_log
            for side, m, child_a, child_b in rows:
                require(9 % degree((child_a,child_b)) == 0, "unsolved compact child")
                total += m*(1 if side == 1 else -Q)*logs[packed((child_a,child_b))]
            e = total*pow(Q*multiplicity, -1, GROUP) % GROUP
            require(e == int(exponent) and anchor.pow_mod(e, f) == norm((u,v)), "incorrect terminal logarithm")
            known[u,v] = e
        terminal_exponents.update(known)
        require(not observed, "unarchived terminal exponent")
        for witness in data["pullback_alternatives"]:
            source = int(witness["source"],16)
            scalar = int(witness["scalar_source"],16)
            cofactors = [int(k,16) for k in witness["scalar_cofactors"]]
            e = (pow(Q,-1,GROUP)*logs[scalar] + 9*h_log - sum(logs[k] for k in cofactors)) % GROUP
            require(e == int(witness["source_log"]) and anchor.pow_mod(e,f) == norm(coefficient_pair(source)),
                    "incorrect extended pullback source")
            rhs = (pow(Q,-1,GROUP)*e + 18*h_log) % GROUP
            require(rhs == int(witness["product_log"]), "incorrect extended pullback total")
            product = polynomial(1)
            places = set()
            for k,m in witness["factors"]:
                place = coefficient_pair(int(k,16))
                places.add(place)
                product = product*norm(place).pow_mod(m,f) % f
            require(len(places & aggregate.keys()) == 1 and product == anchor.pow_mod(rhs,f),
                    "extended pullback does not give the named denominator relation")
        pole_power = Q**2*36 + Q*18*sum(lower.values())
        require(pole_power == 9216, "incorrect accumulated pole term")
        offset = (pole_power*h_log + sum(aggregate[k]*e for k,e in known.items())) % GROUP
        require(offset == int(data["known_log"]), "incorrect aggregate numerical contribution")
        expected = norm(bottom).pow_mod(Q**2, f) * anchor.pow_mod(-offset % GROUP, f) % f
        header = line((mask_of(f), mask_of(omega), mask_of(expected)))
        remaining = "".join(line((*k,e)) for k,e in aggregate.items() if k not in known)
        checked = int(run(backend, ["--field-product"], header + remaining))
        require(checked == len(aggregate) - len(known), "missing field-product terms")
        print(f"{name} passed 516 numerator splits, {len(aggregate):,} distinct denominator factors, "
              f"{len(known)-len(scalars)} full terminal logarithms, {len(scalars)} scalar-table entries, "
              f"and the whole product with {checked:,} unknown factors.", flush=True)
    require(not (all_companions & all_terminals), "a nonlinear companion is a listed denominator quadratic")
    require(Counter(map(degree,all_companions)) == {18:477,27:339}, "incorrect companion degree census")
    if args.pullbacks:
        projected_closure(args.pullbacks,args.jobs,all_terminals,all_companions,terminal_exponents)


if __name__ == "__main__":
    main()
