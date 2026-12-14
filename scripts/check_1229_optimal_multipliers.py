"""Verify exact product losses, signed cliques and lifting bounds in degree 1229.

The default checks the packed orbit counts. --tables CENSUS ATLAS reconstructs
them from the two outputs of check_1229_projection_classes.cpp. --generate
with that compiled backend regenerates the two outputs as well.
"""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import file_digest, sha256
import json
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_conjugate_cover import FILE, DIGEST
from check_1229_long_covers import (
    D, FIELD, FLOOR, KNOWN, M, N, P, Q, R, ROOTS, S, require, seven, sumset,
)
from check_1229_projection_classes import (
    DATA, generate, read_records, signed_orbit_table, support_table,
)

ARCHIVE = DATA/"degree-1229-cover-occupancy.bin.gz"
SHA = "9ac049c58baa4d09ea8d5261a4e2526678b96ceab30943012d1d11102c833163"
LENGTH = 1564 * 10**9
OPT = (13783, 25555, 39939)
SIGNED = [(1191, 24487), (13304, 8227), (13648, 9310), (17989, 22739),
          (11925, 44863), (362, 11942), (6280, 15281), (16289, 21584),
          (12275, 1660), (8569, 17900), (6974, 21385), (8538, 14757),
          (376, 16636), (12116, 3057), (17607, 12762), (16726, 39444)]
UNSIGNED = [7165, 3294, 1378, 3117, 1394, 4390, 2615, 1792, 3840, 57, 4567, 5628, 7124, 41, 872, 5587]


def rebuild(census, atlas):
    digests = json.loads((DATA/"degree-1229-sparse-norm-prime-orbits.json").read_text())
    for path, name in ((census, "sparse_census"), (atlas, "atlas")):
        with path.open("rb") as source:
            require(file_digest(source, "sha256").hexdigest() ==
                    digests["small_prime_inputs_sha256"][name], "wrong input")
    counts = Counter(d for d, *_ in read_records(census, 319583, 4))
    values = bytes(counts.pop(key, 0) for key, in read_records(atlas, 700565, 1))
    require(not counts, "missing projected class")
    return values


def profile(raw):
    reps, rows = signed_orbit_table(P, Q)
    qreps, cols = signed_orbit_table(Q, P)
    mixed = len(reps)*Q
    require(len(raw) == mixed+1+len(qreps) and not raw[mixed]
            and sum(raw) == 319583 and sha256(raw).hexdigest() == SHA, "wrong orbit archive")
    bits = gzip.decompress(FILE.read_bytes())
    require(sha256(bits).hexdigest() == DIGEST, "wrong incidence table")
    first = [sum(raw[i*Q:(i+1)*Q]) for i in range(len(reps))]
    second = list(raw[mixed+1:])
    for i in range(len(reps)):
        for b in range(1, Q):
            v = raw[i*Q+b]
            bit = i*(Q-1)+b-1
            require(bool(v) == bool(bits[bit//8] & (1 << (bit % 8))), "incidence mismatch")
            second[cols[b][0]] += v

    def weight(a, b):
        i, u = rows[a]
        return raw[i*Q+(b*u) % Q]

    def loss(a, b):
        return first[rows[a][0]]+second[cols[b][0]]-weight(a, b)

    best = [(a, b) for a in reps for b in range(1, Q) if loss(a, b) <= 37676]
    require(best == [(93, b) for b in OPT] and all(loss(*t) == 37676 for t in best),
            "incorrect optimum")
    require([weight(93, -b) for b in OPT] == [0, 1, 0], "wrong inverse obstruction")
    print("Maximum primitive products:", ROOTS-37676)
    return weight, loss


def signed_maximum(weight):
    # The two allowed inverse-pair types have n rotations each.
    b = (OPT[0], OPT[2])
    masks = []
    for t in b:
        row = []
        for u in b:
            x = 0
            for h in range(N):
                if all(not weight(93, sign*v*pow(2, e, Q))
                       for sign in (1, -1) for v, e in ((u, h), (t, -h))):
                    x |= 1 << h
            row.append(x)
        masks.append(row)
    graph = []
    for row in masks:
        for j in range(N):
            graph.append(sum((((x << j) | (x >> (N-j))) & ((1 << N)-1)) << (i*N)
                             for i, x in enumerate(row)))
    require(all(not (x >> i & 1) for i, x in enumerate(graph)), "loop")
    best = []
    hist = Counter()

    def visit(available, chosen):
        nonlocal best
        hist[len(chosen)] += 1
        if len(chosen) > len(best):
            best = chosen
        while available:
            bit = available & -available
            available -= bit
            i = bit.bit_length()-1
            visit(available & graph[i], chosen+[i])

    for i in (0, N):
        visit(graph[i], [i])
    counts = [2458, 539531, 14013058, 49400884, 26912642, 2685365, 46702]
    require(len(best) == len(counts) and all(hist[k]*N == k*c for k, c in enumerate(counts, 1)),
            "incorrect clique counts")
    print("Exactly 46,702 optimal signed coordinate sets of size 14. Pair indices:", best)
    return [coordinate(0 if i < N else 2, i % N) for i in best]


def coordinate(t, j):
    sign = 1 if j < N else -1
    return (93*sign*pow(2, j % N, P) % P, OPT[t]*sign*pow(2, j % N, Q) % Q)


def check_family(points, signed, optimal, weight, loss):
    if signed:
        points = points + [(P-a, Q-b) for a, b in points]
    x, y = zip(*points)
    require(len(set(x)) == len(set(y)) == len(points) and 0 < min(x) <= max(x) < P
            and 0 < min(y) <= max(y) < Q, "incorrect coordinates")
    require(all(not weight(a, b) for i, a in enumerate(x) for j, b in enumerate(y) if i != j),
            "cross obstruction")
    losses = [loss(a, b) for a, b in points]
    if optimal:
        require(set(losses) == {37676}, "nonoptimal multiplier")
    passed = ROOTS-sum(losses)
    require(passed == {14: 785007550, 16: 784932198, 32: 784314912}[len(points)],
            "incorrect common success count")
    print(len(points), "columns. Roots passing every column:", passed)


def lifting():
    size = seven(M)
    epsilon = Fraction(46, 10**9)
    require((Fraction(2*FIELD, M*M)+3*(isqrt(FIELD)+1))/size < epsilon**4, "character error")
    d = ROOTS+1+32*N
    lost = Fraction(1, size)+13*(Fraction(d, FLOOR)+(isqrt(d)+1)*epsilon)
    orbit = Fraction(N, Q)-(isqrt(N)+1)*epsilon
    small = min((orbit-lost)/(N*Q), (1-lost)/(P*Q))
    fixed = (1-Fraction(d, R))*(1-Fraction(d, S))
    budget = LENGTH*(ROOTS+1+64)
    require(budget < FLOOR < D and small > 0 and fixed > 0, "incorrect avoidance bounds")
    cases = [(size, FLOOR, 0), (size, D, 1), (seven(KNOWN*FLOOR), FLOOR, 1),
             (sumset(KNOWN//Q*FLOOR**2, 6), FLOOR, 1)]
    cases.extend((sumset(KNOWN//Q*FLOOR**a, 6), FLOOR, a) for a in range(2, 14))
    lower = min(v*small*fixed*(1-Fraction(budget, bound))**a for v, bound, a in cases)
    require(lower > 2**680, "insufficient choices")
    print(f"More than 2^680 choices per input, each with {LENGTH} shifts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--tables", type=Path, nargs=2)
    group.add_argument("--generate", type=Path)
    args = parser.parse_args()
    raw = gzip.decompress(ARCHIVE.read_bytes())
    if args.generate:
        with TemporaryDirectory() as tmp:
            census, atlas = Path(tmp)/"census.bin", Path(tmp)/"atlas.bin"
            supports = support_table()
            cert = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
            generate(args.generate.resolve(), "census", f"{len(supports)}\n"+"".join(
                f"{a} {b} {c}\n" for a, b, c, _ in supports), census)
            generate(args.generate.resolve(), "atlas", str(int(cert["modulus_hex"], 16))+"\n", atlas)
            require(rebuild(census, atlas) == raw, "regeneration mismatch")
    if args.tables:
        require(rebuild(*args.tables) == raw, "projection mismatch")
    weight, loss = profile(raw)
    check_family(signed_maximum(weight), True, True, weight, loss)
    check_family([coordinate(*divmod(i, 2*N)) for i in UNSIGNED], False, True, weight, loss)
    check_family(SIGNED, True, False, weight, loss)
    lifting()


if __name__ == "__main__":
    main()
