"""Replay the Product quotient with only relative cubic leaves."""
import argparse
import gzip
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import comb, gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_degree57 import require
from check_1229_norm_height import sparse_root
from check_1229_product_lines import BLOCK, Q, SIZE, children
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

STEM = DATA / "degree-1229-product-shorter"
COUNT = 2*SIZE+1


def stopping_shifts():
    """Coefficients of log H1 at a common power q^3 of the quotient."""
    q, w = Q, 1025-4*Q
    a = [0, 240*q**3, 240*q**3+120*q**2*w]
    a.append(a[-1]+60*q*w**2)
    b = [0, 120*q**3, 120*q**3+60*q**2*w]
    uniform = {x+y-z for i, x in enumerate(a) for y in a[i:] for z in b}
    require(len(uniform) == 30, "uniform shifts collide")

    # A type (m, j, sign) has degree 2m and exponent sign*q**(j+level),
    # where level is 3, 2 or 1 for m equal to 240, 120 or 60.
    states = [(0, Counter({(240, 0, 1): 2, (120, 1, -1): 1}))]
    small = {0}
    for steps in range(1, 4):
        following = []
        for value, places in states:
            for (m, j, sign), count in places.items():
                if not count or m < 60:
                    continue
                level = {240: 3, 120: 2, 60: 1}[m]
                updated = places.copy()
                updated[m, j, sign] -= 1
                updated[m//2, j, sign] += 1025
                updated[m//2, j+1, -sign] += 4
                require(sum(updated.values())+2 == 5+1028*steps, "wrong size")
                following.append((value+sign*m*q**(level+j), updated))
        states = following
        small.update(v for v, _ in states)
    require(len(small) == 18 and len(uniform | small) == 41, "wrong shift counts")
    return uniform | small


def quotient(field, row):
    g = polynomial(2)
    r = sparse_root("product", field).pow_mod(1 << 160, field)
    a, d = (polynomial(int(row[k], 16)) for k in ("numerator", "denominator"))
    require((a.degree(), d.degree()) == (960, 291) and a == r*g.pow_mod(298, field)*d % field,
            "invalid quotient")
    factors = sorted(mask_of(f) for f, n in a.factor()[1] for _ in range(n))
    require(len(set(factors)) == len(factors) == 2 and all(p.bit_length() == 481 for p in factors),
            "wrong numerator factorization")
    denominator = Counter({mask_of(f): n for f, n in d.factor()[1]})
    pivot, = [p for p in denominator if p.bit_length() == 241]
    known = Counter({2: 3, 0xb: 1, 0x6c1: 1, 0x15529b: 1})
    small = Counter({0xd: 1, 0x1aeb: 1})
    require(denominator == known + small + Counter([pivot]), "wrong denominator factorization")
    logs = full_logarithms()
    # Recover the calibrated cubic from the earlier full-group sextic pair.
    receipt = json.loads((DATA / "degree-1229-product-endpoint-equations.json").read_text())
    h = 1+2*logs[3]
    pair = int(receipt["sextic_pair_log"], 16)
    logs[0xb] = (pair-3*h)*pow(pow(Q, -1, GROUP)-1, -1, GROUP) % GROUP
    for p in [*known, 3]:
        require(g.pow_mod(logs[p], field) == polynomial(p), "invalid known logarithm")
    e = -298-sum(n*logs[p] for p, n in known.items())
    w = 1025-4*Q
    k = (480-120)*Q**3+(240-60)*Q**2*w+120*Q*w**2
    require(k == 965801533440, "wrong correction")
    z = e*Q**3+k*h
    shifts = [0]+[e*Q**3+c*h for c in stopping_shifts()]
    require(z in shifts, "missing final product")
    require(all(gcd(a-b, GROUP) == 1 for i, a in enumerate(shifts) for b in shifts[:i]),
            "nonprimitive quotient of stages")
    for p in PRIMES:
        base = g.pow_mod(GROUP//p, field)
        test = r.pow_mod(Q**3*(GROUP//p), field)
        require(all(base.pow_mod(s % p, field) != test for s in shifts), "known prime failure")
    counts = [2*comb(3,j)*1025**(3-j)*4**j for j in range(4)]
    for j in range(3):
        counts[j+1] += comb(2,j)*1025**(2-j)*4**j
    counts[3] += sum(small.values())
    require(counts == [2153781250, 26265625, 106600, 146] and sum(counts) == 2180153621,
            "wrong signed multiplicities")
    return factors, pivot


def inputs(backend, mod, field, row):
    factors, pivot = quotient(field, row)
    first = list(zip(factors, row["first"], strict=True))
    masks = sorted(x for p, j in first for x in children(backend, mod, p, j))
    masks.append(pivot)
    require(len(set(masks)) == COUNT, "repeated degree-240 parent")
    return list(zip(masks, row["second"], strict=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--lines", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid model")
    mod = mask_of(field)
    row = json.loads(STEM.with_suffix(".json").read_text())
    pairs = inputs(args.dyadic, mod, field, row)
    data = gzip.decompress(STEM.with_suffix(".bin.gz").read_bytes())
    require(len(data) == COUNT*BLOCK.size, "bad line archive")

    def check(i):
        parents = children(args.dyadic, mod, *pairs[i])
        indices = BLOCK.unpack_from(data, i*BLOCK.size)
        records = "".join(f"{p} {j}\n" for p, j in zip(parents, indices, strict=True))
        proc = subprocess.run([args.lines.resolve(), "--cubics"], input=records, text=True,
                              stdout=subprocess.PIPE, check=True)
        require(int(proc.stdout) == SIZE, "missing cubic checks")

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, range(COUNT)))
    print(COUNT*SIZE, "final lines,", COUNT*SIZE**2+2, "relative cubic occurrences")


if __name__ == "__main__":
    main()
