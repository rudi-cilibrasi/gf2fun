"""Check the least Hermitian pencil degree for the first Seroussi or Product septic."""
import argparse
import json
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, full_logarithms
from check_1229_degree56 import verify
from check_1229_degree57 import require
from check_1229_dyadic import halving_relation, native_rows
from check_1229_hermitian_descent import (
    F, K, Q, T, binary_factors, coefficient_norm, element, numerator, pencil, product,
    relative_factor,
)
from check_1229_product_septic import degree, eliminate, evaluate
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

TARGETS = {
    "seroussi": (0x1006083165445b43bf7ec1510b3f3def3cc9, "seroussi-56", 33),
    "product": (0x10008cc5c6be26dabc6fe48657bf9aba7cf1, "degree56", 18),
}
# Residual degrees, relative counts before halving and binary counts afterwards.
COUNTS = {
    "seroussi": [
        ([1, 1, 1, 2, 2, 4, 6], {1: 980, 2: 495, 3: 362, 4: 261, 6: 1},
         {1: 2, 10: 2, 20: 976, 40: 269063, 60: 1391}),
    ],
    "product": [
        ([1, 1, 2, 3, 4, 6], {1: 1021, 2: 490, 3: 341, 4: 269, 6: 1},
         {1: 2, 10: 1, 20: 1018, 40: 277287, 60: 1370}),
        ([1, 2, 2, 2, 4, 6], {1: 1046, 2: 495, 3: 328, 4: 270, 6: 1},
         {1: 2, 10: 1, 20: 1043, 40: 278323, 60: 1357}),
    ],
}


def path(backend, field, name):
    target, file, last = TARGETS[name]
    row = json.loads((DATA / f"degree-1229-{file}.json").read_text())[name]
    mask = verify(row, field, name)
    for index in (row["pencil_index"], row["second_indices"][0], last):
        edges = native_rows(backend, "expand-lines", mask_of(field), [(mask, index)])
        require(len(edges) == 1029 and all(p == mask for p, *_ in edges), "bad edges")
        halving_relation(mask, (e[1:] for e in edges), field)
        child, a, b = min(e[1:] for e in edges)
        require((a, b) == (1, 0) and 2*(child.bit_length()-1) == mask.bit_length()-1,
                "wrong branch")
        mask = child
    require(mask == target, "wrong septic")


def kernel(p, n):
    z = F.gen()
    basis, columns = [], []
    for i in range(n):
        for j in range(i, n):
            for a in ((F.one(), z) if i != j else (F.one(),)):
                h = [[F.zero() for _ in range(n)] for _ in range(n)]
                h[i][j], h[j][i] = a, a**Q
                basis.append(h)
                r = numerator(h) % p
                col = []
                for l in range(7):
                    b = (r[l]+r[l]**Q)/(z+z**Q)
                    col.extend([r[l]+b*z, b])
                columns.append(col)
    rows = [list(row) for row in zip(*columns)]
    pivots = eliminate(rows, n*n)
    require(len(pivots) == 14, "incidence rank")
    for j in sorted(set(range(n*n))-set(pivots)):
        h = basis[j]
        for l, i in enumerate(pivots):
            for a in range(n):
                for b in range(n):
                    h[a][b] += rows[l][j]*basis[i][a][b]
        require((numerator(h) % p).is_zero(), "kernel error")
        yield h


def minors(h):
    triples = list(combinations(range(len(h)), 3))
    for i, j, k in triples:
        for cols in triples:
            yield sum((h[i][a]*h[j][b]*h[k][c] for a, b, c in permutations(cols)), K.zero())


def minimal(p):
    a, b = kernel(p, 4)
    line = [[a[i][j]+T*b[i][j] for j in range(4)] for i in range(4)]
    common = K.zero()
    for f in minors(line):
        common = common.gcd(f)
    require(common.is_one() and any(f.degree() == 3 for f in minors(line)), "cubic solution")
    require(len(list(kernel(p, 5))) == 11, "quartic dimension")


def relation(p, h, field, target, expected):
    require(len(h) == 5 and all(len(row) == 5 for row in h), "matrix shape")
    require(all(c**Q == h[j][i] for i, row in enumerate(h) for j, c in enumerate(row)),
            "not Hermitian")
    require(all(f.is_zero() for f in minors(h)), "rank above two")
    require(any(h[i][i]*h[j][j] != h[i][j]*h[j][i] for i, j in combinations(range(5), 2)),
            "rank below two")
    rest, rem = divmod(numerator(h), p)
    require(rem.is_zero() and not rest.is_zero(), "missing target")
    degrees = sorted(f.degree() for f, e in rest.factor()[1] for _ in range(e))
    pieces = pencil(h)
    source = sum((c*T**(i+Q*j) for i, row in enumerate(h) for j, c in enumerate(row)), K.zero())
    require(len(pieces) == Q+1 and max(f.degree() for f in pieces) == 4
            and product(pieces).monic() == source.monic(), "source mismatch")
    terms = Counter({2: 80*Q, 3: 160*Q})
    for f in pieces:
        terms.update(binary_factors(coefficient_norm(f)))
    for f, e in binary_factors(coefficient_norm(rest)).items():
        terms[f] -= Q*e
    require(evaluate(terms, field) == polynomial(target).pow_mod(Q, field), "norm identity")
    counts = Counter(degree(x) for x, e in terms.items() if e)
    require((degrees, counts) == expected[:2], "wrong pencil factors")
    print("Pencil counts", counts, flush=True)
    return terms


def finish(terms, indices, backend, field, target, expected):
    parents = sorted(x for x, e in terms.items() if e and degree(x) > 3)
    require(len(parents) == len(indices), "wrong number of halvings")
    result = Counter({x: Q*e for x, e in terms.items() if degree(x) <= 3})
    edges = native_rows(backend, "expand-lines", mask_of(field), zip(parents, indices))
    groups = {x: [] for x in parents}
    for x, y, a, b in edges:
        groups[x].append((y, a, b))
    for x, children in groups.items():
        halving_relation(x, children, field)
        w = terms[x]
        m = (x.bit_length()-1)//2
        result.update({2: Q*m*w, 3: 2*Q*m*w})
        for y, a, b in children:
            result[y] += w*(a-Q*b)
    result = {x: e for x, e in result.items() if e}
    require(evaluate(result, field) == polynomial(target).pow_mod(Q**2, field), "combined identity")
    logs = full_logarithms()
    known = {x: e for x, e in result.items() if degree(x) == 1}
    exponent = sum(logs[x]*e for x, e in known.items()) % GROUP
    require(evaluate(known, field) == polynomial(2).pow_mod(exponent, field), "wrong multiplier")
    counts = Counter(x.bit_length()-1 for x in result)
    require(counts == expected[2], "wrong final counts")
    require(gcd(exponent, GROUP) == 1, "multiplier is not primitive")
    print("Final binary degrees", counts, "and primitive multiplier")
    return {x: e for x, e in result.items() if x not in known}, exponent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--product", action="store_true", help="check both Product witnesses")
    args = parser.parse_args()
    name = "product" if args.product else "seroussi"
    target = TARGETS[name][0]
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid field")
    path(args.dyadic, field, name)
    p = relative_factor(target)
    require(p.degree() == 7 and mask_of(coefficient_norm(p)) == target, "bad norm")
    minimal(p)
    cert = json.loads((DATA / f"degree-1229-{name}-rank.json").read_text())
    records = cert if args.product else [cert]
    outputs = []
    for row, expected in zip(records, COUNTS[name], strict=True):
        h = [[element(x) for x in values] for values in row["matrix"]]
        terms = relation(p, h, field, target, expected)
        outputs.append(finish(terms, row["indices"], args.dyadic, field, target, expected))
    if args.product:
        (a, e), (b, f) = outputs
        common = a.keys() & b.keys()
        print([(x, a[x], b[x]) for x in sorted(common)])
        require(len(common) == 2 and gcd(e-f, GROUP) == 1, "pair check failed")
        print("Two shared factors and primitive quotient")


if __name__ == "__main__":
    main()
