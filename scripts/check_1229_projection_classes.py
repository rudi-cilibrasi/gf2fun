"""Count the projected Frobenius orbits of every irreducible degree-1229 pentanomial.

Build with c++ -O3 -march=native -std=c++17 -fopenmp scripts/check_1229_projection_classes.cpp -lntl -lgmp -o /tmp/projections.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_projection_classes.py /tmp/projections.
Add --powers 3 to compare all signed words of weight at most three in both directions.
Add --atlas and install NumPy to replay the two-factor coverage of all small-subgroup elements.
"""

import argparse
import csv
import gzip
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_1229_sparse_exponents import representatives
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

BYTES = (N+8)//8
P, Q = PRIMES[:2]
ONE = (3).to_bytes(BYTES, "little")


def support_table():
    with gzip.open(DATA / "degree-1229-irreducible-supports.csv.gz", "rt") as infile:
        records = [tuple(map(int, (r["a"], r["b"], r["c"], r["missing_mask"])))
                   for r in csv.DictReader(infile)]
    if len(records) != 319583 or len({r[:3] for r in records}) != len(records):
        raise ArithmeticError("incomplete support census")
    return records


def generate(backend, mode, payload, destination):
    with tempfile.TemporaryFile("w+") as source, destination.open("wb") as output:
        print(KNOWN, P, Q, file=source)
        source.write(payload)
        source.seek(0)
        subprocess.run([backend, mode], stdin=source, stdout=output, check=True)


def read_records(path, count, columns):
    width = BYTES * columns
    if path.stat().st_size != count * width:
        raise ArithmeticError(f"wrong length for {path.name}")
    with path.open("rb") as source:
        for block in iter(lambda: source.read(width * 2048), b""):
            for i in range(0, len(block), width):
                yield tuple(block[j:j+BYTES] for j in range(i,i+width,BYTES))


def independently_compute(field_mask, exponent):
    field = polynomial(field_mask)
    root = polynomial(2).pow_mod(exponent, field)
    mask = minimal_polynomial(mask_of(root), field_mask)
    return min(mask, int(f"{mask:b}"[::-1], 2)).to_bytes(BYTES, "little")


def load_census(path, supports):
    joint, small_p, small_q = Counter(), Counter(), Counter()
    order_c = {}
    repeated = []
    for i, (d, p, q, c) in enumerate(read_records(path, len(supports), 4)):
        a,b,k,missing = supports[i]
        for key in (d,p,q,c):
            if key != ONE and (key[-1].bit_length() != N % 8 + 1 or not key[0] & 1):
                raise ArithmeticError("invalid degree or constant coefficient in orbit mask")
        if (p == ONE) != bool(missing & 1) or (q == ONE) != bool(missing & 2):
            raise ArithmeticError(f"small-prime test mismatch at taps {(a,b,k)}")
        if c == ONE:
            raise ArithmeticError(f"trivial cofactor projection at taps {(a,b,k)}")
        if i in (0, len(supports)//2, len(supports)-1):
            modulus = (1<<N) | (1<<a) | (1<<b) | (1<<k) | 1
            expected = tuple(independently_compute(modulus, e) for e in (GROUP//(P*Q), GROUP//P, GROUP//Q, KNOWN))
            if expected != (d,p,q,c):
                raise ArithmeticError(f"independent minimal polynomials differ at taps {(a,b,k)}")
        joint[d] += 1
        small_p[p] += 1
        small_q[q] += 1
        if c in order_c:
            repeated.append((order_c[c], (a,b,k)))
        else:
            order_c[c] = (a,b,k)
    if repeated:
        print("All cofactor-projection repetitions:", repeated)
    print("Distinct classes at pq, p, q, C:", len(joint), len(small_p), len(small_q), len(order_c))
    print("Multiplicity -> number of classes at pq:", dict(sorted(Counter(joint.values()).items())))
    print("Nonidentity class occupancies at p:", sorted(v for k,v in small_p.items() if k != ONE))
    print("Nonidentity class occupancies at q:", sorted(v for k,v in small_q.items() if k != ONE))
    if len(supports) == 319583:
        expected = {1:202340, 2:46265, 3:7050, 4:777, 5:81, 6:7, 8:1}
        if Counter(joint.values()) != expected or len(order_c) != len(supports):
            raise ArithmeticError("projected-orbit multiplicities differ from the reported census")
        if len(small_p) != 16 or len(small_q) != 20:
            raise ArithmeticError("an individual small-prime orbit is missing")
    return order_c


def signed_orbit_table(prime, other):
    """Record the signed shift taking each nonzero residue to its orbit representative."""
    rows = [None] * prime
    representatives = []
    for a in range(1,prime):
        if rows[a] is not None:
            continue
        index = len(representatives)
        representatives.append(a)
        u, multiplier = a, 1
        for j in range(N):
            if rows[u] is not None or rows[-u] is not None:
                raise ArithmeticError("short signed orbit")
            rows[u] = (index, multiplier)
            rows[-u] = (index, -multiplier % other)
            u = 2*u % prime
            multiplier = multiplier * ((other+1)//2) % other
        if u != a:
            raise ArithmeticError("incomplete signed orbit")
    return representatives, rows


def atlas_products(path, census, supports, modulus):
    import numpy as np

    reps, normalize = signed_orbit_table(P,Q)
    q_reps, q_normalize = signed_orbit_table(Q,P)
    mixed = len(reps)*Q
    count = mixed+1+len(q_reps)
    if count != 700565:
        raise ArithmeticError("incorrect small-subgroup orbit count")
    survived = Counter()
    anchor_key = None
    for row, (joint, _, _, _) in zip(supports, read_records(census, len(supports), 4), strict=True):
        if row[3] == 0:
            survived[joint] += 1
        if row[:3] == (2,6,15):
            anchor_key = joint
    found, anchor = 0, None
    allowed = np.zeros((len(reps)+1,Q),dtype=np.uint32)
    seen = set()
    for i, (key,) in enumerate(read_records(path,count,1)):
        if key in seen:
            raise ArithmeticError("duplicate signed class in the atlas")
        seen.add(key)
        if i < mixed:
            j,b = divmod(i,Q)
            a = reps[j]
        else:
            a = 0
            b = 0 if i == mixed else q_reps[i-mixed-1]
        if i in (1, mixed//2, mixed, count-1):
            exponent = (GROUP//P)*a + (GROUP//Q)*b
            if independently_compute(modulus, exponent) != key:
                raise ArithmeticError("independent CRT coordinate check failed")
        if key == anchor_key:
            anchor = (a,b)
        if key not in survived:
            continue
        found += 1
        multiplicity = (survived[key] << 12) + 1
        if a:
            allowed[j,b] = multiplicity
        elif b:
            j = q_normalize[b][0]
            allowed[-1,[v for v in range(1,Q) if q_normalize[v][0] == j]] = multiplicity
        else:
            allowed[-1,0] = multiplicity
    if found != len(survived) or anchor is None or not all(anchor):
        raise ArithmeticError("missing an eligible projection or the Seroussi anchor")
    # For each target (a,b) and each conjugate (u,v) of the anchor count whether
    # (a-u,b-v) belongs to the eligible root set, reducing by the common signed shift.
    coordinates = np.arange(Q)
    extrema = []
    for sign in (1,-1):
        least, most = N+1, 0
        least_pairs, most_pairs = 2**30, 0
        for a in [*reps,0]:
            counts = np.zeros(Q,dtype=np.uint32)
            u,v = (sign*anchor[0]) % P, (sign*anchor[1]) % Q
            for j in range(N):
                delta = (a-u) % P
                index, multiplier = normalize[delta] if delta else (-1,1)
                counts += allowed[index, (multiplier*(coordinates-v)) % Q]
                u,v = 2*u % P, 2*v % Q
            shifts, pairs = counts % 4096, counts >> 12
            least = min(least,int(shifts.min()))
            most = max(most,int(shifts.max()))
            least_pairs = min(least_pairs,int(pairs.min()))
            most_pairs = max(most_pairs,int(pairs.max()))
        extrema.append((least,most,least_pairs,most_pairs))
    print("Joint CRT classes occupied by survivors:", found, "of", count)
    print("Seroussi signed representative in CRT coordinates:", anchor)
    print("Minimum and maximum conjugates giving an eligible second root:", min(x[0] for x in extrema), max(x[1] for x in extrema))
    print("Minimum and maximum ordered root pairs:", min(x[2] for x in extrema), max(x[3] for x in extrema))
    if found != 256511 or (min(x[0] for x in extrema), max(x[1] for x in extrema),
                           min(x[2] for x in extrema), max(x[3] for x in extrema)) != (364,1229,450,3687):
        raise ArithmeticError("the small-subgroup representation counts differ")
    return extrema


def compare(path, weight, field, sparse):
    count = {2:1227, 3:1000827}[weight]
    matches = [0,0]
    forward, inverse = set(), set()
    for i, (powers, e) in enumerate(zip(read_records(path, count, 2), representatives(weight), strict=True)):
        forward.add(powers[0])
        inverse.add(powers[1])
        for j, key in enumerate(powers):
            if i in (1,count//2,count-1) or key in sparse:
                k = (e if j == 0 else pow(e,-1,COFACTOR)) % COFACTOR
                # Adding C before projection inserts the known, nontrivial K-torsion twist g^C.
                if independently_compute(field, KNOWN*(k+COFACTOR)) != key:
                    raise ArithmeticError(f"independent exponent check failed at row {i}")
            if key in sparse:
                matches[j] += 1
                print("Exact match", ("forward","inverse")[j], "taps", sparse[key], "signed exponent", e)
    print(f"{count:,} exponent classes checked each way. Forward and inverse matches:", *matches)
    if min(len(forward),len(inverse)) != count:
        raise ArithmeticError("two signed classes coincide in one direction")
    common = len(forward & inverse)
    print("Signed projection classes common to both directions:", common)
    if common != (3 if weight == 2 else 7):
        raise ArithmeticError("unexpected overlap of the two directions")
    return matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--powers", type=int, choices=(2,3))
    parser.add_argument("--atlas", action="store_true", help="verify two-factor coverage of the small subgroup (requires NumPy)")
    args = parser.parse_args()
    supports = support_table()
    with tempfile.TemporaryDirectory() as temp:
        cache = Path(temp)
        census = cache / "census.bin"
        generate(args.backend.resolve(), "census",
                 f"{len(supports)}\n" + "".join(f"{a} {b} {c}\n" for a,b,c,_ in supports), census)
        sparse = load_census(census, supports)
        if args.powers or args.atlas:
            modulus = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"],16)
        if args.atlas:
            atlas = cache / "atlas.bin"
            generate(args.backend.resolve(), "atlas", f"{modulus}\n", atlas)
            atlas_products(atlas,census,supports,modulus)
        if args.powers:
            path = cache / "transfers.bin"
            generate(args.backend.resolve(), f"powers{args.powers}", f"{modulus}\n", path)
            compare(path, args.powers, modulus, sparse)


if __name__ == "__main__":
    main()
