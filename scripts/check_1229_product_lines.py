"""Verify the entire third halving of the degree-56 Product norm."""
import argparse
import gzip
import json
import struct
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd, prod
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_degree56 import verify
from check_1229_degree57 import require
from check_1229_dyadic import native_rows
from check_1229_floor_71 import FLOOR, audit
from check_1229_norm_height import sparse_root
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

CERT = DATA / "degree-1229-product-lines.bin.gz"
Q, SIZE = 1024, 1029
BLOCK = struct.Struct("<1029H")


def children(backend, modulus, parent, j):
    edges = native_rows(backend, "expand-lines", modulus, [(parent, j)])
    require(all(p == parent and 2*(x.bit_length()-1) == parent.bit_length()-1
                for p, x, _, _ in edges), "wrong parent or child degree")
    require(Counter((a, b) for _, _, a, b in edges) == {(1, 0): 1025, (0, 1): 4},
            "wrong edge weights")
    masks = sorted({x for _, x, _, _ in edges})
    require(len(masks) == SIZE, "repeated child")
    return masks


def third(backend, parents, data):
    indices = BLOCK.unpack(data)
    lines = "".join(f"{p} {j}\n" for p, j in zip(parents, indices, strict=True))
    proc = subprocess.run([backend.resolve()], input=lines, text=True, check=True,
                          stdout=subprocess.PIPE)
    require(int(proc.stdout) == SIZE, "missing third-level checks")


def multipliers(row, field):
    h = (1+2*full_logarithms()[3]) % GROUP
    e = int(row["offset"])
    w = 1025-4*Q
    start = 560*Q**3+280*Q**2*w
    end = start+140*Q*w**2
    require(end == 1051679928320 and gcd(140*Q*h, GROUP) == 1, "bad step")
    require([1025**3, 12*1025**2, 48*1025, 64] ==
            [1076890625, 12607500, 49200, 64], "wrong path counts")
    # All shifts are measured against the same Frobenius power of the root.
    shifts = [0, Q**3*e, Q**3*(e+560*h), Q**3*e+start*h]
    for i in range(4):
        for j in range(4-i):
            for k in range(4-i-j):
                shifts.append(Q**3*e+(end-140*Q*(i-Q*j+Q**2*k))*h)
    require(len(shifts) == 24 and all(gcd(a-b, GROUP) == 1
            for i, a in enumerate(shifts) for b in shifts[:i]), "nonprimitive quotient")
    r = sparse_root("product", field).pow_mod(1 << 519, field)
    for p in PRIMES:
        g = polynomial(2).pow_mod(GROUP//p, field)
        value = r.pow_mod(GROUP//p, field)
        require(all(g.pow_mod(z % p, field) != value for z in shifts), "known prime failure")
    size = 1+1025**2+2*1025*4*Q+16*Q**2
    require(size == 26224642 and size-13-sum((size+p-1)//p for p in PRIMES) == 26223353,
            "wrong range count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--lines", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    audit()
    require(FLOOR > 2**71 and GROUP//prod(PRIMES) < 2**943, "cofactor bound")
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid model")
    modulus = mask_of(field)
    row = json.loads((DATA / "degree-1229-degree56.json").read_text())["product"]
    parent = verify(row, field)
    masks = children(args.dyadic, modulus, parent, row["pencil_index"])
    pairs = list(zip(masks, row["second_indices"], strict=True))
    with gzip.open(CERT, "rb") as stream:
        data = stream.read()
    require(len(data) == SIZE*BLOCK.size, "wrong archive length")
    multipliers(row, field)

    def check(i):
        parents = children(args.dyadic, modulus, *pairs[i])
        third(args.lines, parents, data[i*BLOCK.size:(i+1)*BLOCK.size])

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, range(SIZE)))
    print(SIZE**2, "split lines,", SIZE**3, "binary degree-140 occurrences")


if __name__ == "__main__":
    main()
