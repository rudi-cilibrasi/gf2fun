"""Verify reduced sparse-root logarithm equations and their explicit quadratic descents."""

import argparse
from collections import Counter
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_norm_height import checked_norm, sparse_root
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import DEGREE, mask_of


ARCHIVE = DATA / "degree-1229-sieved-quotients.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_quotient(name, row, field, base):
    x = polynomial(2)
    r = sparse_root(name, field)
    j, exponent, shift = (row[key] for key in ("frobenius", "sparse_power", "generator_power"))
    require(0 <= j < DEGREE and exponent >= 1 and gcd(exponent, COFACTOR) == 1 and shift >= 0,
            "invalid exponent in the sparse-root identity")
    residual, small = [], []
    terms = Counter()
    for side, sign in [("numerator", 1), ("denominator", -1)]:
        piece = row[side]
        binary_degree = int(piece["mask_hex"], 16).bit_length()-1
        require(binary_degree > 0 and binary_degree % 20 == 0, "unexpected residual degree")
        residual.append(checked_norm(piece, binary_degree//20))
        cofactor = polynomial(int(row[side+"_small"], 16))
        require(not cofactor.is_zero(), "zero cofactor")
        small.append(cofactor)
        for factor, multiplicity in cofactor.factor()[1]:
            terms[mask_of(factor)] += sign*int(multiplicity)
    terms[2] -= shift
    a, b = (p*s for p, s in zip(residual, small, strict=True))
    require(a.gcd(b).is_one() and (r.pow_mod(exponent << j, field)*x.pow_mod(shift, field)*b-a) % field == 0,
            "full sparse-root quotient fails")
    logs = {int(k, 16): int(v) for k, v in row["known_logs"].items()}
    require(set(logs) == {p for p, m in terms.items() if m}, "wrong list of known logarithms")
    for p, v in logs.items():
        require(0 <= v < COFACTOR and polynomial(p).pow_mod(KNOWN, field) == base.pow_mod(v, field),
                "known-factor field power fails")
    offset = sum(m*logs[p] for p, m in terms.items() if m) % COFACTOR
    require(offset == int(row["offset"]), "incorrect combined logarithm")
    denominator = small[1]*x.pow_mod(shift, field) % field
    require(gcd(offset, COFACTOR) == 1 and
            all(small[0].pow_mod(GROUP//p, field) != denominator.pow_mod(GROUP//p, field)
                for p in PRIMES), "known quotient is not primitive")
    require((r.pow_mod(KNOWN*(exponent << j), field)*residual[1].pow_mod(KNOWN, field)
             - base.pow_mod(offset, field)*residual[0].pow_mod(KNOWN, field)) % field == 0,
            "projected two-place equation fails")
    return [(mask_of(p), p.degree()//20) for p in residual]


def verify_halvings(backend, field_mask, row, parents):
    steps = row["halving_steps"]
    require(len(steps) == len(parents), "missing halving choices")
    jobs = [(p, s) for (p, d), s in zip(parents, steps, strict=True) if s is not None]
    if not jobs:
        raise ValueError("empty halving certificate")
    require(all(isinstance(s, int) and s > 0 for p, s in jobs), "invalid line index")
    known_parents = dict(parents)
    request = "\n".join([str(field_mask), *(f"{p} {s}" for p, s in jobs)])+"\n"
    proc = subprocess.run([str(backend.resolve()), "expand-lines"], input=request, text=True,
                          capture_output=True, check=True)
    expansions = {p: {} for p, _ in jobs}
    for line in proc.stdout.splitlines():
        parent, child, source, residual = map(int, line.split())
        require(parent in expansions and child not in expansions[parent] and child >= 2 and
                source >= 0 and residual >= 0 and source+residual > 0, "malformed expansion")
        expansions[parent][child] = source, residual
    children = Counter()
    inv = pow(1024, -1, COFACTOR)
    for sign, (p, degree) in zip((1, -1), parents, strict=True):
        if p not in expansions:
            children[p] += sign
            continue
        edges = expansions[p]
        absolute = 20*known_parents[p]
        require(degree % 2 == 0 and
                sum((f.bit_length()-1)*m for f, (m, _) in edges.items()) == 1025*absolute//2 and
                sum((f.bit_length()-1)*m for f, (_, m) in edges.items()) == 4*absolute//2,
                "incomplete affine source or compact cofactor")
        for child, (src, res) in edges.items():
            d = child.bit_length()-1
            require(absolute//2 % d == 0, "child outside the half field")
            children[child] += sign*(inv*src-res)
    histogram = Counter((p.bit_length()-1)//gcd(p.bit_length()-1, 20)
                        for p, v in children.items() if v % COFACTOR)
    require(dict(histogram) == {int(d): n for d, n in row["child_degrees"].items()},
            "wrong signed residual degree census")
    return dict(sorted(histogram.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, help="compiled scripts/degree_1229_dyadic.cpp")
    args = parser.parse_args()
    data = json.loads(ARCHIVE.read_text())
    field_mask = int(data["model_modulus_hex"], 16)
    field = polynomial(field_mask)
    base = polynomial(2).pow_mod(KNOWN, field)
    require(set(data["roots"]) == {"product", "seroussi"}, "missing sparse root")
    for name, row in data["roots"].items():
        places = verify_quotient(name, row, field, base)
        print(f"{name}: reduced quotient, relative degrees {[d for _, d in places]}", flush=True)
        if args.dyadic:
            children = verify_halvings(args.dyadic, field_mask, row, places)
            print(f"{name}: verified signed child degree counts {children}", flush=True)


if __name__ == "__main__":
    main()
