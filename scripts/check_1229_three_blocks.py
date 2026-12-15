"""Verify three sparse roots via degree-1200 representatives with three factors.

Build degree_1229_dyadic.cpp and pass the executable with --dyadic.
Optionally export sorted signed masks or check the final cofactor logarithm.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from math import gcd, prod
from pathlib import Path

from check_1229_additive_quartics import TABLE
from check_1229_paired_descents import relation
from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_dyadic import native_rows
from check_1229_quartic_ray import ROWS, require
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

Q = 1024
K = prod(PRIMES)
C = GROUP//K


CASES = [(40759769, 100, 3), (15965485, 120, 2), (18785955, 140, 2)]


def initial(row, i, cases=CASES):
    model = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "generator model")
    sparse = json.loads((DATA/"degree-1229-additive-quartics.json").read_text())[i]
    r = polynomial(int(sparse["root"], 16))
    f = modulus(1229, list(ROWS)[i])
    require(irreducible(f) and f.compose_mod(r, field) == 0, "wrong sparse root")
    g = polynomial(2)
    n, j, s = row["index"], row["frobenius"], row["shift"]
    require(n == cases[i][0] and (j, s) == (n % 1229, 149*(n//1229)), "search row")
    R = r.pow_mod(1 << j, field)
    V = polynomial(int(row["V"], 16))
    A = polynomial(int(row["numerator"], 16))
    require(V.degree() == 40 and A.degree() == 1200
            and R*g.pow_mod(s, field)*V % field == A, "initial identity")
    logs = full_logarithms()
    b = (s+sum(m*logs[mask_of(v)] for v, m in V.factor()[1])) % GROUP
    h = (1+2*logs[3]) % GROUP
    require(g.pow_mod(b, field) == V*g.pow_mod(s, field) % field
            and g.pow_mod(h, field) == g**3+g, "known logs")
    parents = sorted(mask_of(p) for p, m in A.factor()[1] if m == 1)
    _, t, _ = cases[i]
    degrees = [p.bit_length()-1 for p in parents]
    require(degrees == [1200-8*t, 4*t, 4*t], "three irreducibles")
    print("V factors", [(hex(mask_of(v)), m) for v, m in V.factor()[1]], flush=True)
    # Express the two previous terminal scalars against the same power of r.
    other = []
    for d, name, m, k in [(1140, "additive-quartics", TABLE[i][-1], 30),
                          (1120, "paired-descents", 560*Q**2+280*Q*(1025-4*Q), 20)]:
        hit = json.loads((DATA/f"degree-1229-{name}.json").read_text())[i]["hit"]
        _, a, _, e = relation(hit, d, r, field, logs)
        other.append(((1 << k)*e+m*h)*pow(2, j+20-a-k, GROUP) % GROUP)
    return field, R, g, parents, b, h, other


def expand(args, field, pairs):
    model = mask_of(field)

    def block(items):
        rows = native_rows(args.dyadic, "expand-lines", model, [(p, j) for p, j, _ in items])
        counts = Counter((p, a, b) for p, x, a, b in rows)
        require(counts == {(p, a, b): n for p, _, _ in items
                           for a, b, n in [(1, 0, 1025), (0, 1, 4)]}, "line counts")
        weights = {p: w for p, _, w in items}
        require(all(2*(x.bit_length()-1) == p.bit_length()-1 for p, x, _, _ in rows),
                "child degree")
        return [(x, weights[p]*(a-Q*b)) for p, x, a, b in rows]

    result = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        for edges in pool.map(block, [pairs[i:i+8] for i in range(0, len(pairs), 8)]):
            result.update(edges)
    require(len(result) == 1029*len(pairs), "repeated child")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--row", type=int, choices=(1, 2, 3))
    parser.add_argument("--export", type=Path)
    parser.add_argument("--log", type=int)
    args = parser.parse_args()
    if args.row is None and (args.log is not None or args.export):
        parser.error("select a row for logarithm verification or export")
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-three-blocks.json"
    rows = json.loads(path.read_text())
    require(len(rows) == 3, "row count")
    for i, row in enumerate(rows):
        if args.row is None or i+1 == args.row:
            verify(args, row, i)


def verify(args, row, i, cases=CASES):
    field, R, g, parents, b, h, previous = initial(row, i, cases)
    _, t, count = cases[i]
    u = 600*Q**2+count*t*Q*(1025-4*Q)
    scalars = [0, -b*Q**2, (600*h-b)*Q**2, u*h-b*Q**2]
    require(u == {100: -314265600, 120: -125583360, 140: -251371520}[t], "scalar")
    all_shifts = scalars+previous
    require(all(gcd(x-y, GROUP) == 1 for j, x in enumerate(all_shifts)
                for y in all_shifts[:j]), "nonprimitive quotient")
    power = R.pow_mod(Q**2, field)
    values = [power*g.pow_mod(-z % GROUP, field) % field for z in all_shifts]
    require(all(v.pow_mod(GROUP//p, field) != 1 for p in PRIMES for v in values),
            "known prime test")
    print("six shifts and four known primes verified", flush=True)
    first = [(p, j, 1) for p, j in zip(parents, row["first"], strict=True)]
    low = expand(args, field, first)
    high = sorted(p for p in low if p.bit_length() == 2*t+1)
    require(len(high) == count*1029, "second round size")
    last = [(p, j, low[p]) for p, j in zip(high, row["last"], strict=True)]
    leaves = expand(args, field, last)
    require(Counter(leaves.values()) == {1: count*1025**2, -Q: count*8200, Q**2: count*16},
            "second weights")
    other = {p: Q*w for p, w in low.items() if p.bit_length() != 2*t+1}
    require(not leaves.keys() & other.keys(), "overlap")
    require(Counter(other.values()) == ({} if count == 3 else {Q: 1025, -Q**2: 4}),
            "short branch")
    leaves.update(other)
    require(len(leaves) == count*1029**2+(3-count)*1029, "support")
    print(i+1, len(leaves), "distinct factors verified", flush=True)
    if args.export:
        with args.export.open("w") as out:
            print("mask,weight", file=out)
            for x in sorted(leaves):
                print(hex(x), leaves[x], sep=",", file=out)
    if args.log is not None:
        require(g.pow_mod(K*(args.log % C), field) == values[3].pow_mod(K, field),
                "incorrect projected logarithm")
        index = gcd(C, scalars[-1]+args.log)
        require(R.pow_mod(GROUP//index, field) == 1, "order check")
        print("root order", GROUP//index)
    return leaves.keys()


if __name__ == "__main__":
    main()
