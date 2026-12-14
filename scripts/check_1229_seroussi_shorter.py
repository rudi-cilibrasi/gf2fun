"""Verify two signed reductions of the Seroussi pentanomial in degree 1229."""
import argparse
import gzip
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_degree57 import require
from check_1229_norm_height import sparse_root
from check_1229_product_lines import BLOCK, Q, SIZE, children
from check_1229_product_shorter import COUNT, stopping_shifts
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

PREFIX = DATA / "degree-1229-seroussi-shorter"
CASES = {
    972: (3427, [3, 7, 7, 0x6cd, 0x117555], [0x165, 0x187]),
    172: (3874, [2, 3, 3, 3, 0x1f0cdd], [0x1d85, 0x8c93]),
}


def prepare(field, rows, dyadic):
    modulus = mask_of(field)
    g = polynomial(2)
    r = sparse_root("seroussi", field)
    logs = full_logarithms()
    h = 1+2*logs[3]
    shifts = [0]
    seen = set()
    pairs = []
    for j, row in zip(CASES, rows, strict=True):
        s, known, small = CASES[j]
        a, d = (polynomial(int(row[k], 16)) for k in ("numerator", "denominator"))
        require((a.degree(), d.degree()) == (960, 291) and
                a == r.pow_mod(1 << j, field)*g.pow_mod(s, field)*d % field, "quotient mismatch")
        factors = sorted(mask_of(f) for f, n in a.factor()[1] for _ in range(n))
        require(len(set(factors)) == len(factors) == 2 and all(p.bit_length() == 481 for p in factors),
                "wrong numerator")
        denominator = Counter({mask_of(f): n for f, n in d.factor()[1]})
        pivot, = [p for p in denominator if p.bit_length() == 241]
        require(denominator == Counter([pivot]+small+known), "wrong denominator")
        require(seen.isdisjoint(factors+[pivot]+small), "shared original factor")
        seen.update(factors+[pivot]+small)
        for p in set(known+[3]):
            require(g.pow_mod(logs[p], field) == polynomial(p), "logarithm mismatch")
        e = -s-sum(logs[p] for p in known)
        # Normalize both formulas to the same conjugate of the original root.
        shifts.extend((e*Q**3+c*h) << (972-j) for c in sorted(stopping_shifts()))
        first = list(zip(factors, row["first"], strict=True))
        masks = sorted(x for p, i in first for x in children(dyadic, modulus, p, i))
        masks.append(pivot)
        require(len(set(masks)) == COUNT, "repeated parent")
        pairs.extend(zip(masks, row["second"], strict=True))
    require(len(shifts) == 83 and all(gcd(x-y, GROUP) == 1
            for i, x in enumerate(shifts) for y in shifts[:i]), "nonunit shift difference")
    for p in PRIMES:
        base = g.pow_mod(GROUP//p, field)
        test = r.pow_mod((GROUP//p) << 1002, field)
        require(all(base.pow_mod(t % p, field) != test for t in shifts), "known prime failure")
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--lines", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid model")
    rows = json.loads(PREFIX.with_suffix(".json").read_text())
    pairs = prepare(field, rows, args.dyadic)
    data = gzip.decompress(PREFIX.with_suffix(".bin.gz").read_bytes())
    require(len(pairs) == 2*COUNT and len(data) == len(pairs)*BLOCK.size, "invalid archive length")
    mod = mask_of(field)

    def check(i):
        parents = children(args.dyadic, mod, *pairs[i])
        indices = BLOCK.unpack_from(data, i*BLOCK.size)
        records = "".join(f"{p} {j}\n" for p, j in zip(parents, indices, strict=True))
        proc = subprocess.run([args.lines.resolve(), "--cubics"], input=records, text=True,
                              stdout=subprocess.PIPE, check=True)
        require(int(proc.stdout) == SIZE, "missing cubic checks")

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, range(len(pairs))))
    print(len(pairs)*SIZE, "checked lines, 3403 primitive ratios among 83 products")


if __name__ == "__main__":
    main()
