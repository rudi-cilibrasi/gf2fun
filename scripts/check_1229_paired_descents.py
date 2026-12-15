"""Verify three degree-56 reductions and compare partial stops with degree 57.

Run check_1229_additive_quartics.py first for the degree-57 pencils.
Use the same --lines and --dyadic executables.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx
from check_1229_additive_quartics import TABLE, Q, ROWS, require
from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_product_lines import children, excluded
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

C = GROUP//prod(PRIMES)
PARAMETERS = [(235, 59878183), (822, 72435456), (991, 8732443)]


EXCLUSIONS = [({830}, set()), (set(), {7095}), (set(), {2268})]


def relation(hit, degree, root, field, logs):
    n, d, j, s, v, u, p = [int(x, 0) for x in hit]
    require(d == degree and (j, s) == (n % 1229, 149*(n//1229)), "search index")
    g = polynomial(2)
    V, U, P = map(polynomial, (v, u, p))
    require((V.degree(), U.degree(), P.degree()) == (60, 1180-d, d)
            and irreducible(P), "degree pattern")

    def known(f):
        total = 0
        for a, m in f.factor()[1]:
            e = logs[mask_of(a)]
            require(g.pow_mod(e, field) == a, "incorrect small log")
            total += m*e
        return total

    a, b = known(U), known(V)
    e = (a-b-s) % GROUP
    require(all(gcd(x, GROUP) == 1 for x in (a, b, a-b, s, e)), "nonunit")
    require(P*g.pow_mod(e, field) % field == root.pow_mod(1 << j, field), "identity")
    return p, j, s, e


def stops(root, field, j, e, h, base, stride, lo, hi, final, expected):
    inv = pow(2, -j, GROUP)
    offset = (e+base*h)*inv % GROUP
    step = stride*h*inv*pow(Q, -1, GROUP) % GROUP
    require(gcd(step, GROUP) == 1 and hi-lo < min(PRIMES), "stride")
    bad = excluded(root, field, offset, -step, lo, hi)
    require(bad == expected, "known-prime exclusions")
    require(final not in bad and lo <= final <= hi, "final test")
    values = [(offset+t*step) % C for t in range(lo, hi+1) if t not in bad]
    require(gcd(prod_mod(values), C) == 1, "collision with sparse root")
    print(lo, hi, sorted(bad), len(values), flush=True)
    return values


def prod_mod(xs):
    result = 1
    for x in xs:
        result = result*int(x) % C
    return result


def compare(xs, ys):
    # Evaluate the monic product over the smaller family at all other offsets.
    ring = fmpz_mod_poly_ctx(C)
    level = [ring([-y, 1]) for y in ys]
    while len(level) > 1:
        level = [a*b for a, b in zip(level[::2], level[1::2])] + (level[-1:] if len(level)%2 else [])
    require(level[0].degree() == len(ys), "product degree")
    values = level[0].multipoint_evaluate(xs)
    require(len(values) == len(xs) and gcd(prod_mod(values), C) == 1, "cross collision")


def pencils(args, field, p, row):
    masks = children(args.dyadic, mask_of(field), p, row["first"])
    pairs = list(zip(masks, row["last"], strict=True))

    def check(block):
        lines = "".join(f"{x} {j}\n" for x, j in block)
        result = subprocess.run([args.lines.resolve(), "--fourteen"], input=lines,
                                text=True, check=True, stdout=subprocess.PIPE)
        require(int(result.stdout) == len(block), "missing lines")

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, [pairs[i:i+32] for i in range(0, len(pairs), 32)]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lines", type=Path, required=True)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid field")
    logs = full_logarithms()
    h = (1+2*logs[3]) % GROUP
    g = polynomial(2)
    require(g.pow_mod(h, field) == g**3+g, "denominator log")
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-paired-descents.json"
    quartics = json.loads((DATA/"degree-1229-additive-quartics.json").read_text())
    rows = json.loads(path.read_text())
    for taps, a, b, counts, params, bad in zip(
            ROWS, quartics, rows, TABLE, PARAMETERS, EXCLUSIONS, strict=True):
        root = polynomial(int(a["root"], 16))
        f = modulus(1229, taps)
        require(irreducible(f) and f.compose_mod(root, field) == 0, "sparse root")
        require(all(root.pow_mod(GROUP//p, field) != 1 for p in PRIMES), "known tests")
        p, j, s, e = relation(b["hit"], 1120, root, field, logs)
        require((j, s) == params, "parameters")
        pencils(args, field, p, b)
        xs = stops(root, field, j, e, h, 560, 280, -4*Q, 1025, 1025-4*Q, bad[0])
        _, j, _, e = relation(a["hit"], 1140, root, field, logs)
        _, v, c, _, _ = counts
        lo, hi = -1025*c-Q*v, 1536+4*Q*c
        ys = stops(root, field, j, e, h, 1520-760*c, 380, lo, hi, lo+hi, bad[1])
        compare(ys, xs)
        print(taps, "verified", 1+len(xs)+len(ys), flush=True)


if __name__ == "__main__":
    main()
