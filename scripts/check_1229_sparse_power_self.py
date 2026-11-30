"""Verify small-odd-power separation for every sparse degree-1229 root.

By default repeat the composite-ring and two small-prime counts, and lift the
seventh-power matches in the original field. For the full NTL census use
--scanner BINARY --projected sparse.poly --work-dir DIRECTORY. The projector
and the sparse input are described in check_1229_norm_power_transfers.py.
Scratch checkpoints occupy 2.62 GB; the default four threads need about 4 GB RAM.
"""
import argparse
import array
from collections import Counter
import gzip
import hashlib
import json
from math import comb, gcd
import os
from pathlib import Path
import subprocess
import sys

from flint import fmpz_mod_poly_ctx

from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial

P, Q = PRIMES[:2]
ROWS, BLOCK, WIDTH = 319583, 2048, 1024
ORBIT = 2*N
SOURCE, TARGET = 198840, 176563
RECEIPT = DATA/"degree-1229-sparse-power-self.json"


def signed_table(prime, other):
    result = {}
    inverse = pow(2, -1, other)
    for rep in range(1, prime):
        if rep in result:
            continue
        x, correction = rep, 1
        for _ in range(N):
            assert x not in result and -x % prime not in result
            result[x] = (rep, correction)
            result[-x % prime] = (rep, -correction)
            x, correction = 2*x % prime, correction*inverse % other
        assert x == rep
    return result


def arithmetic(receipt):
    powers = range(1, P, 2)
    large = GROUP//(P*Q)
    cofactor = GROUP//(P*Q*PRIMES[2]*PRIMES[3])
    assert all(gcd(a, GROUP) == 1 for a in powers)
    nodes = [pow(a, ORBIT, large) for a in powers]
    ring = fmpz_mod_poly_ctx(large)
    level = [ring([-h, 1]) for h in nodes]
    while len(level) > 1:
        level = [level[i]*level[i+1] if i+1 < len(level) else level[i] for i in range(0, len(level), 2)]
    discriminant = 1
    for value in level[0].derivative().multipoint_evaluate(nodes):
        discriminant = discriminant*int(value) % large
    assert discriminant == int(receipt["derivative_product_mod_large"]) and gcd(discriminant, large) == 1

    table, other = signed_table(P, Q), signed_table(Q, P)
    left = Counter(table[a][0] for a in powers)
    right = Counter(other[a][0] for a in powers)
    joint = Counter((table[a][0], table[a][1]*a % Q) for a in powers)
    count = ORBIT*len(powers)
    x, y, xy = [ORBIT*sum(comb(c, 2) for c in histogram.values()) for histogram in (left, right, joint)]
    observed = [comb(count, 2)-x-y+xy, x-xy, y-xy, xy]
    assert observed == receipt["relative_indices_1_p_q_pq"]
    assert count == 45313230 and len(left) == 15 and min(left.values()) == max(left.values()) == 1229
    assert len(right) == 19 and min(right.values()) == 947 and max(right.values()) == 999
    assert (2**68)**14 > cofactor and count-max(left.values())-max(right.values())-15 == 45310987


def linked_pair():
    import csv

    with gzip.open(DATA/"degree-1229-irreducible-supports.csv.gz", "rt") as stream:
        taps = {i: tuple(int(r[j]) for j in ("a", "b", "c"))
                for i, r in enumerate(csv.DictReader(stream)) if i in (SOURCE, TARGET)}
    source, target = (166, 249, 332), (332, 726, 1089)
    assert taps == {SOURCE: source, TARGET: tuple(N-j for j in reversed(target))}
    models = json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
    field = polynomial(int(next(m for m in models if m["q"] == 1024)["modulus_hex"], 16))
    roots = json.loads((DATA/"degree-1229-additional-three-prime-logarithms.json").read_text())["roots"]
    u, v = [polynomial(int(next(r for r in roots if tuple(r["taps"]) == t)["root_hex"], 16))
            for t in (source, target)]
    assert modulus(N, source).compose_mod(u, field) == modulus(N, target).compose_mod(v, field) == 0
    assert u.pow_mod(7, field) == v.pow_mod(1 << 284, field)


def native(args, receipt):
    with args.projected.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == receipt["input_sha256"]
    report = subprocess.run([args.scanner.resolve(), args.projected.resolve(), args.work_dir.resolve(),
                             str(2*WIDTH-1)], env=dict(os.environ, OMP_NUM_THREADS=str(args.threads)),
                            check=True, text=True, stdout=subprocess.PIPE)
    matches = [f"hit {TARGET} {b} {SOURCE} {7*b}" for b in range(1, (2*WIDTH-1)//7+1, 2)]
    assert report.stdout.splitlines() == matches + [f"entries {ROWS*WIDTH} fingerprint pairs 146 field pairs 146"]
    digest = hashlib.sha256()
    for start in range(0, ROWS, BLOCK):
        data = (args.work_dir/f"{2*WIDTH-1}-{start}.sig").read_bytes()
        assert len(data) == 8*WIDTH*min(ROWS-start, BLOCK)
        if sys.byteorder != "little":
            words = array.array("Q")
            words.frombytes(data)
            words.byteswap()
            data = words.tobytes()
        digest.update(data)
    assert digest.hexdigest() == receipt["signatures_le64_sha256"]
    print(f"Verified {ROWS*WIDTH:,} entries, 146 paired keys and the complete signature digest.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("scanner", "projected", "work-dir"):
        parser.add_argument("--"+option, type=Path)
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    options = (args.scanner, args.projected, args.work_dir)
    if args.threads < 1 or (any(options) and not all(options)):
        parser.error("the native replay requires a scanner, projected input and working directory")
    receipt = json.loads(RECEIPT.read_text())
    arithmetic(receipt)
    linked_pair()
    print("18,435 signed exponent orbits pass the modular separation test; all 146 links lift.")
    if args.scanner:
        native(args, receipt)
