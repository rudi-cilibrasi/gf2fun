"""Reduce the three quartic roots to logarithms of binary degree 380.

Build check_1229_additive_quartics.cpp, degree_1229_dyadic.cpp and
check_1229_product_lines.cpp. Use --jobs to parallelize final degree checks.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_dyadic import native_rows
from check_1229_quartic_ray import ROWS, require
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

Q = 1024
TABLE = [
    (3, 3, 2, 3702340, 1835301601280),
    (1, 2, 3, 4760150, 2650946928640),
    (3, 1, 3, 4759123, 3058968821760),
]


def initial(row, taps, field, logs, counts):
    a, b, c, size, scalar = counts
    index, degree, j, s, v, u, p = map(lambda x: int(x, 0), row["hit"])
    require(degree == 1140 and (j, s) == (index % 1229, 149*(index//1229)), "search index")
    root = polynomial(int(row["root"], 16))
    f = modulus(1229, taps)
    require(irreducible(f) and f.compose_mod(root, field) == 0, "wrong sparse root")
    g = polynomial(2)
    right, left, parent = map(polynomial, (v, u, p))
    require([f.degree() for f in (right, left, parent)] == [60, 40, 1140]
            and irreducible(parent), "degree pattern")
    r = root.pow_mod(1 << j, field)
    require((r*g.pow_mod(s, field)*right+parent*left) % field == 0, "initial identity")

    def logarithm(poly):
        total = 0
        for factor, mult in poly.factor()[1]:
            value = logs[mask_of(factor)]
            require(g.pow_mod(value, field) == factor, "incorrect known logarithm")
            total += mult*value
        return total % GROUP

    e = (logarithm(left)-logarithm(right)-s) % GROUP
    h = logarithm(g**3+g)
    require((parent*g.pow_mod(e, field)) % field == r, "bad offset")
    first = 1520*Q**3
    second = first-760*c*Q**3
    third = second+380*Q**2*(1536-Q*b-c*(1025-4*Q))
    require(third == scalar and size == 1024+1536*1029+a+b*1029+c*1029**2,
            "accumulation")
    offsets = [0]+[(e*Q**3+t*h) % GROUP for t in (0, first, second, third)]
    require(len(set(offsets)) == (4 if c == 2 else 5), "stage count")
    offsets = sorted(set(offsets))
    require(all(gcd(i-j, GROUP) == 1 for i, j in combinations(offsets, 2)),
            "nonprimitive ratio")
    for prime in PRIMES:
        m = GROUP//prime
        val = r.pow_mod((m*Q**3) % GROUP, field)
        base = g.pow_mod(m, field)
        require(all(val != base.pow_mod(k % prime, field) for k in offsets), "prime check")
    print(taps, "degree 1140, primitive offsets and known tests verified", flush=True)
    return p


def split(args, field, parent, row, counts):
    a, b, c, _, _ = counts
    values = [field, parent]+[int(x, 16) for x in row["coefficients"]]
    require(len(values) == 6, "coefficient count")
    proc = subprocess.run([args.quartics.resolve()], text=True, check=True,
                          input=" ".join(map(str, values))+"\n", stdout=subprocess.PIPE)
    edges = [(s, int(x)) for s, x in (l.split() for l in proc.stdout.splitlines())]
    require(Counter((s, x.bit_length()-1) for s, x in edges) ==
            {("S", 380): 1024, ("S", 760): 1536, ("E", 380): a,
             ("E", 760): b, ("E", 1520): c}, "quartic factor counts")
    high = sorted(x for s, x in edges if x.bit_length() == 1521)
    low = [x for s, x in edges if x.bit_length() == 761]
    children = native_rows(args.dyadic, "expand-lines", field, zip(high, row["first"], strict=True))
    require(Counter((p, i, j) for p, x, i, j in children) ==
            {(p, i, j): n for p in high for i, j, n in [(1, 0, 1025), (0, 1, 4)]}
            and all(x.bit_length() == 761 for _, x, _, _ in children), "first halving")
    low.extend(x for _, x, _, _ in children)
    inputs = list(zip(sorted(low), row["last"], strict=True))

    def check(block):
        text = "".join(f"{p} {i}\n" for p, i in block)
        result = subprocess.run([args.lines.resolve(), "--nineteen"], input=text,
                                text=True, check=True, stdout=subprocess.PIPE)
        require(int(result.stdout) == len(block), "incomplete line verification")

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, [inputs[i:i+32] for i in range(0, len(inputs), 32)]))
    print(len(low), "last lines verified,", counts[3], "degree-380 occurrences", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quartics", type=Path, required=True)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--lines", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid model")
    logs = full_logarithms()
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-additive-quartics.json"
    for row, taps, counts in zip(json.loads(path.read_text()), ROWS, TABLE, strict=True):
        p = initial(row, taps, field, logs, counts)
        split(args, mask_of(field), p, row, counts)


if __name__ == "__main__":
    main()
