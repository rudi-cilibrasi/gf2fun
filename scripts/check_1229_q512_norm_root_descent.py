"""Rebuild and check the q=512 whole-root norm descents for two pentanomials.

Pass the executable compiled from check_1229_q512_norm_root_descent.cpp
with NTL. The script verifies the projected-free field identities and
the scalar offsets with respect to the primitive anchor N(x).
"""
import argparse
import gzip
import hashlib
import json
import subprocess
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from flint import fq_default_ctx, fq_default_poly_ctx
from check_1229_q256_quintic_models import model_field
from check_1229_quartic_norm_logs import read_norm_logs
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, modulus, polynomial


Q = 512


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def unpack(pair):
    return tuple(int(x, 16) for x in pair)


def degree(pair):
    return max(x.bit_length() for x in pair) - 1


def packed(pair):
    a, b = pair
    return sum((((a >> i) & 1) + 2*((b >> i) & 1)) << (2*i) for i in range(degree(pair)+1))


def replay_branch(backend, parent, witness):
    values = [*parent, *(int(v, 16) for v in witness["matrix"])]
    lines = subprocess.check_output([backend.resolve()], input=" ".join(map(str, values))+"\n", text=True)
    rows = sorted(tuple(map(int, line.split())) for line in lines.splitlines())
    canonical = "".join(" ".join(map(str, row))+"\n" for row in rows).encode()
    require(hashlib.sha256(canonical).hexdigest() == witness["signed_rows_sha256"], "incorrect branch digest")
    require(Counter(row[0] for row in rows) == {1: 513, -1: 3}, "wrong number of source or compact roots")
    d = degree(parent)
    terms = Counter()
    for side, multiplicity, a, b in rows:
        require(multiplicity == 1 and degree((a, b)) == d//2, "unexpected child orbit")
        terms[a, b] += multiplicity * (1 if side == 1 else -Q)
    require(len(terms) == 516, "repeated child")
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    require(args.jobs >= 1, "worker count must be positive")
    with gzip.open(DATA / "degree-1229-q512-norm-root-descent.json.gz", "rt") as source:
        data = json.load(source)
    require(data["model"] == [669, 20] and data["q"] == Q, "incorrect Frobenius model")
    f, omega = model_field(*data["model"], q=Q)
    x, one = polynomial(2), polynomial(1)
    logs = read_norm_logs(9)
    constants = fq_default_ctx(2, 2, "w")
    ring = fq_default_poly_ctx(constants)
    coeff = [constants([i & 1, i >> 1]) for i in range(4)]

    def poly4(pair):
        p = packed(pair)
        return ring([coeff[(p >> (2*i)) & 3] for i in range(degree(pair)+1)])

    def evaluate(pair):
        a, b = pair
        return (polynomial(a) + omega*polynomial(b)) % f

    def norm(v):
        return v*v.pow_mod(1 << N, f) % f

    anchor = norm(x)
    h1 = norm(polynomial(6))
    h1_log = (logs[4] + logs[5]) % GROUP
    require(anchor.pow_mod(h1_log, f) == h1, "pole logarithm failed")

    def check_field(terms, expected):
        grouped = defaultdict(lambda: one)
        for term, e in terms.items():
            if e:
                grouped[e] = grouped[e]*evaluate(term) % f
        left, right = one, one
        for e, v in grouped.items():
            if e > 0:
                right = right*v.pow_mod(e, f) % f
            else:
                left = left*v.pow_mod(-e, f) % f
        require(norm(left)*expected % f == norm(right), "signed norm product failed")

    require([r["taps"] for r in data["records"]] == [[27,50,77], [2,6,15]], "incorrect sparse targets")
    for record in data["records"]:
        root = polynomial(int(record["root"], 16))
        j = record["j"]
        require(root.pow_mod(1 << N, f) == root and modulus(N, record["taps"]).compose_mod(root, f) == 0,
                "wrong pentanomial root")
        top = unpack(record["numerator"])
        den = unpack(record["denominator"])
        require(degree(top) == 1152 and root.pow_mod(1 << j, f)*evaluate(den) % f == evaluate(top),
                "initial rational equality failed")
        factors = ring.one()
        small = Counter()
        bottom = None
        for d, m, a, b in record["denominator_factors"]:
            term = unpack([a,b])
            factor = poly4(term)
            require(d == degree(term) and m >= 1 and factor.is_irreducible(), "bad denominator factor")
            factors *= factor**m
            if d == 72:
                require(bottom is None and m == 1, "second unresolved denominator")
                bottom = term
            else:
                require(9 % d == 0, "unresolved small denominator")
                small[term] += m
        require(bottom is not None and factors == poly4(den), "initial denominator factorization failed")
        initial = -sum(m*logs[packed(k)] for k, m in small.items()) % GROUP
        require(initial == int(record["initial_known_log"]), "incorrect first numerical offset")
        require(root.pow_mod(1 << (j+1),f)*norm(evaluate(bottom)) % f
                == anchor.pow_mod(initial,f)*norm(evaluate(top)) % f, "initial norm equality failed")
        targets = [(p, w) for p, key in [(top, "numerator_choices"), (bottom, "denominator_choices")]
                   for w in record[key]]
        require(len(targets) == 4, "incorrect number of branch choices")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            branches = list(pool.map(lambda t: replay_branch(args.backend, *t), targets))
        for (p, _), terms in zip(targets, branches):
            correction = h1.pow_mod(Q*(degree(p)//2),f)
            check_field(terms, norm(evaluate(p)).pow_mod(Q,f)*correction.xgcd(f)[1] % f)
        require(branches[0] != branches[1] and branches[2] != branches[3], "repeated branch choice")
        offset = (Q*initial + Q*(degree(top)-degree(bottom))//2*h1_log) % GROUP
        require(offset == int(record["halved_known_log"]), "incorrect post-halving numerical offset")
        expected = root.pow_mod(1 << (j+10), f)*anchor.pow_mod((-offset) % GROUP, f) % f
        for numerator in branches[:2]:
            for denominator in branches[2:]:
                terms = numerator.copy()
                terms.subtract(denominator)
                profile = Counter(degree(t)//gcd(9, degree(t)) for t,e in terms.items() if e)
                require(profile == {64:516, 4:516}, "incorrect relative-degree profile")
                check_field(terms, expected)
        print(f"{record['name']} at j={j} passed both initial norm factors and all four whole-root expansions.")


if __name__ == "__main__":
    main()
