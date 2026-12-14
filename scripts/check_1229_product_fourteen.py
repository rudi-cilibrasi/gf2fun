"""Eliminate all 1029 septics of the first degree-fourteen Product branch."""
import argparse
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, full_logarithms
from check_1229_degree56 import verify
from check_1229_degree57 import require
from check_1229_dyadic import halving_relation, native_rows
from check_1229_hermitian_descent import F, K, T, bits, element
from check_1229_product_septic import CERT as SEPTIC
from check_1229_product_septic import Q, degree, evaluate, expand, krylov, pencil, restricted_map
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

CERT = DATA / "degree-1229-product-fourteen.json"


def direction_determinant(matrix):
    # Omit the T column, whose coefficient in D is one.
    c, v = matrix[:-1], matrix[-1]
    n = len(c)
    rows = []
    for i in range(n-1):
        rows.append(v[:1]+v[2:])
        if i < n-2:
            v = [sum((a*b for a, b in zip(v, col)), F.zero()) for col in zip(*c)]
    det = F.one()
    for j in range(n-1):
        k = next((i for i in range(j, n-1) if not rows[i][j].is_zero()), None)
        if k is None:
            return F.zero()
        rows[k], rows[j] = rows[j], rows[k]
        det *= rows[j][j]
        for i in range(j+1, n-1):
            f = rows[i][j]/rows[j][j]
            for h in range(j+1, n-1):
                rows[i][h] += f*rows[j][h]
    return det


def screen(row):
    b = row["b"]
    m = len(row["p"])-2
    limit = m*(2*m+1)-1
    fixed, _ = restricted_map(dict(row, b=[b[0], 1, 0, b[3]]))
    shifted, _ = restricted_map(dict(row, b=[b[0], 1, 1, b[3]]))
    delta = [[a+c for a, c in zip(u, v)] for u, v in zip(fixed, shifted)]
    gen = F.gen()**(Q+1)
    poly, basis = K.zero(), K.one()
    for i in range(limit+1):
        x = gen**i
        mat = [[a+x*c for a, c in zip(u, v)] for u, v in zip(fixed, delta)]
        poly += basis*((direction_determinant(mat)+poly(x))/basis(x))
        basis *= T+x
    roots = (T.pow_mod(Q, poly)+T).gcd(poly)
    require(roots(element(b[2])).is_zero(), "missed witness")
    require(poly.degree() == limit, "unexpected determinant degree")
    return sorted(bits(x) for x, _ in roots.roots())


def examples():
    record = json.loads(SEPTIC.read_text())
    require(screen(record["septic"]) == [46362, 353144, 553575, 572192], "septic screen")
    require(screen(record["quintics"][0]) == [629949], "quintic screen")


def branch(dyadic, field):
    root = json.loads((DATA / "degree-1229-degree56.json").read_text())["product"]
    mask = verify(root, field)
    for j in (root["pencil_index"], root["second_indices"][0], 18):
        rows = native_rows(dyadic, "expand-lines", mask_of(field), [(mask, j)])
        require(len(rows) == 1029 and all(x == mask for x, *_ in rows), "bad parent line")
        edges = sorted(row[1:] for row in rows)
        halving_relation(mask, edges, field)
        parent = mask
        mask, l, r = edges[0]
        require((l, r) == (1, 0) and 2*(mask.bit_length()-1) == parent.bit_length()-1,
                "wrong path")
    require(parent.bit_length() == 281 and all(x.bit_length() == 141 for x, _, _ in edges)
            and Counter((l, r) for _, l, r in edges) == {(1, 0): 1025, (0, 1): 4},
            "unexpected septic multiplicities")
    return parent, edges


def substitute(terms, lines, dyadic, field):
    high = sorted(p for p, e in terms.items() if e and degree(p) > 6)
    for p, j in zip(high, lines, strict=True):
        require(p.bit_length() in (161, 241) and terms.pop(p) == -Q, "bad high factor")
        rows = native_rows(dyadic, "expand-lines", mask_of(field), [(p, j)])
        require(rows and all(x == p and degree(y) <= 6 for x, y, _, _ in rows),
                "wrong halving")
        halving_relation(p, (row[1:] for row in rows), field)
        m = (p.bit_length()-1)//2
        terms[2] -= m*Q
        terms[3] -= 2*m*Q
        for _, y, l, r in rows:
            terms[y] -= l-Q*r
    return terms


def check_batch(task):
    backend, dyadic, modulus, rows = task
    field = polynomial(modulus)
    results = []
    for row, source in zip(rows, expand(backend, rows), strict=True):
        krylov(row)
        p, terms = pencil(row, source, field, 6, bound=12)
        require(p == int(row["mask"], 16), "target mismatch")
        results.append((p, substitute(terms, row["halves"], dyadic, field)))
    return results


def variations(parent, shifts, field):
    d = 1
    for i, x in enumerate(shifts):
        for j in range(i):
            d = d*(x-shifts[j]) % COFACTOR
    require(gcd(d, COFACTOR) == 1 and COFACTOR < 2**943, "cofactor separation")
    bad = set()
    for p in PRIMES:
        g = polynomial(2).pow_mod(GROUP//p, field)
        base = polynomial(parent).pow_mod(Q**2*(GROUP//p), field)
        bad.update(i for i, z in enumerate(shifts) if g.pow_mod(z % p, field) == base)
    require(not bad, "known prime failure")
    print(f"All {len(shifts)} products pass known tests and are separated modulo every unknown prime")


def intervals(parent, shifts, counts, h, field):
    """Collect the exponents reached by all partial quintic substitutions."""
    omitted = [i-Q*j+Q**2*k for k in range(4) for j in range(4-k) for i in range(4-k-j)]
    require(len(omitted) == 20 and all(len({r % p for r in omitted}) == 20 for p in PRIMES),
            "coincident small omissions")
    inv = pow(h, -1, GROUP)
    ranges = []
    excluded = 0
    for z, (a, b, c) in zip(shifts, counts, strict=True):
        require(a >= Q-1 and a+b*Q >= Q**2-1 and b >= 3 and c >= 1, "short range")
        lo = (z*inv-b*Q) % GROUP
        size = 1+a+b*Q+c*Q**2
        require(lo+size <= GROUP and size < 2**71, "bad endpoints")
        ranges.append((lo, lo+size))
        excluded += 13+sum((size+p-1)//p for p in PRIMES)
        if c == 1:
            # Only 16 choices leave at most three quintics in this case.
            full = z+h*(a-b*Q+c*Q**2)
            for p in PRIMES[:2]:
                base = polynomial(parent).pow_mod(Q**2*(GROUP//p), field)
                g = polynomial(2).pow_mod(GROUP//p, field)
                for k in (0, 1):
                    for j in range(4-k):
                        for i in range(4-k-j):
                            s = full-h*(i-j*Q+k*Q**2)
                            require(g.pow_mod(s % p, field) != base, "small prime exception")
    ranges.sort()
    require(all(x[1] <= y[0] for x, y in zip(ranges, ranges[1:])), "overlap")
    require(sum(b-a for a, b in ranges) == 3627754936 and excluded == 192469,
            "incorrect interval count")
    print("At least 3627562467 distinct primitive partial substitutions")


def combine(parent, edges, batches, field, logs, *, extend=False):
    result = Counter({2: 140*Q**2, 3: 280*Q**2})
    weights = []
    seen_quintics = set()
    local_counts = [Counter()]
    stream = (pair for batch in batches for pair in batch)
    for (x, l, r), (p, terms) in zip(edges, stream, strict=True):
        require(p == x, "wrong septic order")
        w = l-Q*r
        local = sum(logs[y]*e for y, e in terms.items() if degree(y) == 1) % GROUP
        require(gcd(local, GROUP) == 1, "nonunit septic offset")
        weights.append(w*local)
        if extend:
            five = {y: e for y, e in terms.items() if e and degree(y) == 5}
            seen_quintics.update(five)
            local_counts.append(Counter(w*e for e in five.values()))
        result.update({y: w*e for y, e in terms.items()})
    for p in [x for x, e in result.items() if not e]:
        del result[p]
    counts = Counter(p.bit_length()-1 for p in result)
    require(counts == {1: 2, 2: 1, 4: 3, 5: 6, 10: 99, 20: 52377, 30: 327, 40: 527450,
                       60: 351742, 80: 901234, 100: 210994, 120: 970576},
            "wrong binary counts")
    require(evaluate(result, field) == polynomial(parent).pow_mod(Q**2, field),
            "combined identity failed")
    scalar = {p: e for p, e in result.items() if degree(p) == 1}
    exponent = sum(logs[p]*e for p, e in scalar.items()) % GROUP
    require(evaluate(scalar, field) == polynomial(2).pow_mod(exponent, field), "wrong offset")
    print("relative degrees", Counter(degree(p) for p in result))
    require(gcd(exponent, GROUP) == 1, "nonunit total offset")
    require((sum(weights)+140*Q**2*(logs[2]+2*logs[3])) % GROUP == exponent, "wrong weights")
    shifts = [exponent]+[(exponent-z) % GROUP for z in weights]
    if extend:
        require(seen_quintics == {p for p in result if degree(p) == 5},
                "a cancelled quintic needs an additional pencil")
        require(Counter(result[p] for p in seen_quintics) ==
                {1: 209802, -Q: 1190, Q**2: 2}, "wrong quintic weights")
        combined = Counter()
        for row in local_counts:
            combined.update(row)
        require(combined == Counter(result[p] for p in seen_quintics), "quintic collision")
        counts = [tuple(combined[w]-row[w] for w in (1, -Q, Q**2)) for row in local_counts]
        h = 80*(logs[2]+2*logs[3])
        intervals(parent, shifts, counts, h, field)
        # Cancel the common Frobenius on the second set before testing.
        shifts += [(z+h*(a-Q*b+Q**2*c)) % GROUP
                   for z, (a, b, c) in zip(shifts, counts, strict=True)]
    variations(parent, shifts, field)
    return result, exponent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--backend", required=True, type=Path)
    parser.add_argument("--quintics", type=Path, help="also verify the 210994 quartic pencils")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    modulus = int(model["modulus_hex"], 16)
    field = polynomial(modulus)
    require(irreducible(field) and field.degree() == 1229, "invalid field")
    examples()
    parent, edges = branch(args.dyadic, field)
    rows = json.loads(CERT.read_text())
    require({k: v for k, v in rows[0].items() if k != "halves"} ==
            json.loads(SEPTIC.read_text())["septic"], "changed first pencil")
    require(Counter(d for row in rows for d in row["degrees"]) ==
            {1: 1324, 2: 767, 3: 604, 4: 587, 5: 363, 6: 611, 8: 619, 12: 772},
            "wrong residual counts")
    logs = full_logarithms()
    tasks = [(args.backend, args.dyadic, modulus, rows[i:i+5]) for i in range(0, len(rows), 5)]
    with ProcessPoolExecutor(args.jobs) as pool:
        result, exponent = combine(parent, edges, pool.map(check_batch, tasks), field, logs,
                                   extend=args.quintics is not None)
    if args.quintics:
        from check_1229_product_quintics import verify_quintics
        verify_quintics(result, exponent, logs, args.quintics, args.jobs)


if __name__ == "__main__":
    main()
