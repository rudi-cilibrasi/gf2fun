"""Verify the entire third halving of the degree-56 Product or Seroussi norm."""
import argparse
import gzip
import json
import struct
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd, isqrt, prod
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


def excluded(r, field, offset, step):
    """Find all t for which r*g^(-offset+step*t) fails a known prime test."""
    lo, hi = -8200*Q, 1025**2+16*Q**2
    bad = set()
    for p in PRIMES:
        g = polynomial(2).pow_mod(GROUP//p, field)
        target = (r.pow_mod(GROUP//p, field)*g.pow_mod((-offset+step*lo) % p, field)) % field
        count = min(p, hi-lo+1)
        m = isqrt(count-1)+1
        base = g.pow_mod(-step % p, field)
        require(base != 1, "constant prime test")
        powers = {}
        x = polynomial(1)
        for i in range(m):
            powers[mask_of(x)] = i
            x = (x*base) % field
        jump = base.pow_mod(-m % p, field)
        for j in range(0, count, m):
            i = powers.get(mask_of(target))
            if i is not None and i+j < count:
                bad.update(range(lo+i+j, hi+1, p))
                break
            target = (target*jump) % field
    return bad


def longest(bad):
    positions = [-8200*Q-1, *sorted(bad), 1025**2+16*Q**2+1]
    gaps = Counter(b-a-1 for a, b in zip(positions, positions[1:]))
    return max(gaps), gaps[max(gaps)]


def multipliers(row, field, name="product"):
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
    r = sparse_root(name, field).pow_mod(1 << (row["frobenius"]+30), field)
    for p in PRIMES:
        g = polynomial(2).pow_mod(GROUP//p, field)
        value = r.pow_mod(GROUP//p, field)
        require(all(g.pow_mod(z % p, field) != value for z in shifts), "known prime failure")
    size = 1+1025**2+2*1025*4*Q+16*Q**2
    bad = excluded(r, field, Q**3*e+end*h, 140*Q*h)
    first, second = {"product": (-8384453, -8374649),
                     "seroussi": (-8359996, -8378552)}[name]
    stop = 1025**2+16*Q**2+1
    require(bad == set(range(first, stop, PRIMES[0])) | set(range(second, stop, PRIMES[1])),
            "wrong known exclusions")
    require(size == 26224642 and size-len(bad)-12 == 26223357, "wrong range count")
    require(longest(bad) == (36870, 149 if name == "product" else 150),
            "individual longest run")
    return bad


def load_row(name):
    suffix = "degree56" if name == "product" else "seroussi-56"
    return json.loads((DATA / f"degree-1229-{suffix}.json").read_text())[name]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", required=True, type=Path)
    parser.add_argument("--lines", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--seroussi", action="store_true")
    args = parser.parse_args()
    audit()
    from check_1229_twelve import prefixes
    prefixes(argparse.Namespace(replay=False))
    require(FLOOR > 2**71 and GROUP//prod(PRIMES) < 2**943, "cofactor bound")
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == 1229 and irreducible(field), "invalid model")
    modulus = mask_of(field)
    name = "seroussi" if args.seroussi else "product"
    row = load_row(name)
    parent = verify(row, field, name)
    masks = children(args.dyadic, modulus, parent, row["pencil_index"])
    pairs = list(zip(masks, row["second_indices"], strict=True))
    cert = DATA / "degree-1229-seroussi-lines.bin.gz" if args.seroussi else CERT
    with gzip.open(cert, "rb") as stream:
        data = stream.read()
    require(len(data) == SIZE*BLOCK.size, "wrong archive length")
    bad = multipliers(row, field, name)
    if args.seroussi:
        product = multipliers(load_row("product"), field)
        require(not bad & product and 26224642-len(bad | product)-24 == 26222072,
                "joint count")
        require(longest(bad | product) == (24456, 299), "joint longest run")

    def check(i):
        parents = children(args.dyadic, modulus, *pairs[i])
        third(args.lines, parents, data[i*BLOCK.size:(i+1)*BLOCK.size])

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, range(SIZE)))
    print(SIZE**2, "split lines,", SIZE**3, "binary degree-140 occurrences")


if __name__ == "__main__":
    main()
