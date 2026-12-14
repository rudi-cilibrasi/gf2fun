"""Reconstruct the first Product septic and verify all 201 signed pencil identities."""
import argparse
import gzip
import json
import os
import struct
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, full_logarithms
from check_1229_degree56 import verify
from check_1229_degree57 import require
from check_1229_dyadic import halving_relation, native_rows
from check_1229_hermitian_descent import F, H0, H1, K, Q, T, coefficient_norm, element
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

CERT = DATA / "degree-1229-product-septic.json"


def first_septic(backend, record, field, logs):
    row = json.loads((DATA / "degree-1229-degree56.json").read_text())["product"]
    mask = verify(row, field)
    require(record["lines"] == [row["pencil_index"], row["second_indices"][0], 18],
            "wrong path")
    for index in record["lines"]:
        edges = native_rows(backend, "expand-lines", mask_of(field), [(mask, index)])
        require(len(edges) == 1029 and all(p == mask for p, *_ in edges), "bad edge list")
        halving_relation(mask, (e[1:] for e in edges), field)
        child, left, right = min(e[1:] for e in edges)
        require((left, right) == (1, 0) and 2*(child.bit_length()-1) == mask.bit_length()-1,
                "wrong path multiplicity")
        mask = child
    require(mask == int(record["septic"]["mask"], 16), "wrong target")
    return mask


def expand(backend, rows):
    text = [str(len(rows))]
    for row in rows:
        for name in ("a", "b"):
            coeffs = row[name]
            text.append(" ".join(map(str, [len(coeffs)-1, *coeffs])))
    out = subprocess.run([backend.resolve()], input="\n".join(text)+"\n", text=True,
                         stdout=subprocess.PIPE, check=True)
    return read_sources(out.stdout, len(rows))


def read_sources(text, size):
    stream = iter(text.splitlines())
    sources = []
    for j in range(size):
        index, n = map(int, next(stream).split())
        require(index == j and n > 0, "bad source header")
        source = Counter()
        for _ in range(n):
            p, m = map(int, next(stream).split())
            require(p > 1 and m > 0 and p not in source, "bad source factor")
            source[p] = m
        sources.append(source)
    require(next(stream, None) is None, "extra source data")
    return sources


def evaluate(terms, field):
    groups = {}
    for mask, e in terms.items():
        if e:
            groups[e] = groups.get(e, polynomial(1))*polynomial(mask) % field
    pos = neg = polynomial(1)
    for e, value in groups.items():
        value = value.pow_mod(abs(e), field)
        if e > 0:
            pos = pos*value % field
        else:
            neg = neg*value % field
    require(neg != 0, "zero denominator")
    return pos*neg.xgcd(field)[1] % field


def eliminate(rows, n):
    pivots = []
    for j in range(n):
        k = len(pivots)
        r = next((i for i in range(k, len(rows)) if not rows[i][j].is_zero()), None)
        if r is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        rows[k] = [x/rows[k][j] for x in rows[k]]
        for i in range(len(rows)):
            if i != k and not rows[i][j].is_zero():
                rows[i] = [x+rows[i][j]*y for x,y in zip(rows[i],rows[k])]
        pivots.append(j)
    return pivots


def restricted_map(row):
    """Reduce the two direction matrices, with the constant direction first."""
    p, a, b = (K([element(x) for x in row[name]]) for name in ("p", "a", "b"))
    m = a.degree()
    n = 2*m+1
    z = F.gen()
    s = b[0]
    require(b[1].is_one() and all(c**Q == c for c in b.coeffs()) and not s.is_zero(),
            "bad denominator")
    d = b+s
    basis = [v*T**i for i in range(m+1) for v in (F.one(), z)][1:]

    def pair(x):
        v = (x+x**Q)/(z+z**Q)
        return x+v*z, v

    def lift(f):
        return sum((c*H0**i*H1**(m-i) for i,c in enumerate(f.coeffs())), K.zero()) % p

    cols = []
    for f in (K.one(), d):
        g = lift(f)
        for u in basis:
            w = (lift(u)*f+K([c**Q for c in u.coeffs()])*g) % p
            cols.append([x for i in range(m+1) for x in pair(w[i])])
    rows = [list(r) for r in zip(*cols)]
    require(len(eliminate(rows,n)) == n, "constant direction is deficient")
    return [r[n:] for r in rows], s


def krylov(row):
    """Recover the denominator constant from the restricted linear map."""
    matrix, s = restricted_map(row)
    n = len(matrix)-1
    c = matrix[:n]
    orbit = [matrix[-1]]
    for _ in range(n-1):
        orbit.append([sum((v*u for v,u in zip(orbit[-1],col)),F.zero()) for col in zip(*c)])
    pivots = eliminate(orbit,n)
    free = sorted(set(range(n))-set(pivots))
    require(len(free) == 2, "unexpected dimension")
    trace = F.zero()
    for j in free:
        trace += c[j][j]+sum((c[j][k]*orbit[i][j] for i,k in enumerate(pivots)),F.zero())
    require(trace == s, "Krylov trace differs from the constant term")


def pencil(row, source, field, m, *, bound=6):
    p, a, b = (K([element(x) for x in row[name]]) for name in ("p", "a", "b"))
    require(p.degree() == m+1 and p.leading_coefficient().is_one() and p.is_irreducible()
            and a.degree() == m and b.degree() <= 3 and a.gcd(b).is_one(), "invalid pencil")

    def lift(f):
        return sum((c*H0**i*H1**(m-i) for i, c in enumerate(f.coeffs())), K.zero())

    def bar(f):
        return K([c**Q for c in f.coeffs()])

    rest, rem = divmod(lift(a)*bar(b)+lift(b)*bar(a), p)
    require(rem.is_zero() and not rest.is_zero(), "target does not divide compact")
    degrees = sorted(f.degree() for f, e in rest.factor()[1] for _ in range(e))
    require(degrees == row["degrees"] and max(degrees) <= bound, "wrong residual")
    parent = coefficient_norm(p)
    require(parent.degree() == 20*(m+1) and irreducible(parent), "wrong target norm")
    terms = source.copy()
    terms[2] += 20*m*Q
    terms[3] += 40*m*Q
    for f, e in coefficient_norm(rest).factor()[1]:
        terms[mask_of(f)] -= e*Q
    require(evaluate(terms, field) == parent.pow_mod(Q, field), "pencil identity failed")
    return mask_of(parent), terms


def degree(p):
    d = p.bit_length()-1
    return d//gcd(d, 20)


def combine(record, sources, field, logs):
    target, first = pencil(record["septic"], sources[0], field, 6)
    require(target == int(record["septic"]["mask"], 16), "target norm mismatch")
    pending = {p: e for p, e in first.items() if e and degree(p) == 5}
    require(len(pending) == len(record["quintics"]) == 200, "wrong quintic count")
    terms = Counter({p: Q*e for p, e in first.items() if p not in pending})
    for row, source in zip(record["quintics"], sources[1:], strict=True):
        p, sub = pencil(row, source, field, 4)
        e = pending.pop(p)
        terms.update({f: e*w for f, w in sub.items()})
    result = {p: e for p, e in terms.items() if e}
    require(evaluate(result, field) == polynomial(target).pow_mod(Q*Q, field), "combined identity")
    scalar = {p: e for p, e in result.items() if degree(p) == 1}
    exponent = sum(logs[p]*e for p, e in scalar.items()) % GROUP
    require(evaluate(scalar, field) == polynomial(2).pow_mod(exponent, field), "wrong offset")
    require(Counter(degree(p) for p, e in first.items() if e) ==
            {1: 1032, 2: 532, 3: 342, 4: 266, 5: 200, 6: 164}, "first level counts")
    require(Counter(p.bit_length()-1 for p in result) ==
            {1: 2, 5: 4, 10: 99, 20: 51329, 30: 62, 40: 103714, 60: 68815, 80: 51265, 120: 421},
            "combined counts")
    require(gcd(exponent, GROUP) == 1, "nonprimitive multiplier")
    print("combined", Counter(degree(p) for p in result), Counter(p.bit_length()-1 for p in result))
    return result, exponent


def final_level(args, result, exponent, field, logs):
    parents = sorted(p for p in result if degree(p) in (4, 6))
    with gzip.open(CERT.with_suffix(".bin.gz"), "rb") as stream:
        indices = struct.unpack(f"<{len(parents)}H", stream.read())
    pairs = list(zip(parents, indices, strict=True))
    correction = sum(result[p]*((p.bit_length()-1)//2) for p in parents)
    require(correction == -95114600, "denominator exponent")
    offset = Q*(exponent+correction*(logs[2]+2*logs[3])) % GROUP
    require(gcd(offset, GROUP) == 1, "nonprimitive corrected multiplier")
    if not args.halves:
        def check(group):
            rows = native_rows(args.dyadic, "replay-lines", mask_of(field), group)
            require(len(rows) == len(group) and all(
                x == p and 1024 <= count <= 1029 and d == degree(x)//2
                for (x, count, d), (p, _) in zip(rows, group)), "bad final halving")
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(check, [pairs[i:i+512] for i in range(0, len(pairs), 512)]))
        print("All 51686 final pencils split, corrected multiplier primitive")
        return
    lines = [f"{mask_of(field)} {len(pairs)}"]
    lines.extend(f"{p} {result[p]} {j}" for p, j in pairs)
    lines.extend(f"{p} {Q*e}" for p, e in result.items() if degree(p) in (2, 3))
    out = subprocess.run([args.halves.resolve()], text=True, input="\n".join(lines)+"\n",
                         stdout=subprocess.PIPE, check=True,
                         env={**os.environ, "OMP_NUM_THREADS": str(args.jobs)})
    verify_counts(out.stdout, offset, logs)


def verify_counts(text, offset, logs):
    small, counts, edges = {}, {}, None
    for line in text.splitlines():
        name, *values = line.split()
        if name == "edges":
            require(edges is None and len(values) == 1, "invalid edge count")
            edges = int(values[0])
        else:
            x, e = map(int, values)
            require(name in ("small", "count"), "unknown result type")
            dest = small if name == "small" else counts
            require(x not in dest and e != 0, "duplicate or zero result")
            dest[x] = e
    require(edges == 53184894 and counts == {20: 50, 30: 62, 40: 52804298, 60: 502024},
            "incorrect final degree counts")
    require(len(small) == 50 and all(x.bit_length() == 21 for x in small), "wrong linear part")
    total = (offset+sum(e*logs[x] for x, e in small.items())) % GROUP
    require(gcd(total, GROUP) == 1, "final multiplier is not primitive")
    print(counts, "final multiplier primitive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--backend", required=True, type=Path, help="septic source expander")
    parser.add_argument("--halves", type=Path, help="also expand and collect every last child")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    record = json.loads(CERT.read_text())
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(irreducible(field) and field.degree() == 1229, "invalid field")
    logs = full_logarithms()
    first_septic(args.dyadic, record, field, logs)
    rows = [record["septic"], *record["quintics"]]
    for row in rows:
        krylov(row)
    print("Path and 201 Krylov traces verified")
    groups = [rows[i:i+10] for i in range(0, len(rows), 10)]
    with ThreadPoolExecutor(args.jobs) as pool:
        sources = [s for batch in pool.map(lambda g: expand(args.backend, g), groups) for s in batch]
    result, exponent = combine(record, sources, field, logs)
    final_level(args, result, exponent, field, logs)


if __name__ == "__main__":
    main()
