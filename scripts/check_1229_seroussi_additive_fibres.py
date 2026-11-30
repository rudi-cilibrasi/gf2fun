"""Check a maximal family of actual Seroussi complements and primitive additive triples.

Compile the adjacent C++ file with C++17, -O3 -march=native -fopenmp and
NTL (-lntl). Run with CPython 3.11, NumPy, SymPy and python-flint 0.9.0.
The default cofactor input is the published 24 MB scalar-norm archive.
"""
import argparse
import gzip
import hashlib
import json
import struct
import subprocess
from collections import Counter, deque
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from flint import fmpz_mod_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial
from check_1229_height_two_cubic_census import SECOND
from check_1229_height_two_norm_pairs import labels, load_json, model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K, Q, bits, element, matrix, pencil
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_1229_seroussi_sextic_descent import conjugate
from check_1229_seroussi_sextic_quartics import BANK, packed_cofactor
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA


def source():
    primary = load_json("degree-1229-seroussi-sextic-pencils.json")["cubic"]
    forms = matrix([element(x) for x in primary["hermitian"]])
    model = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    theta = element(model["constant_generator_in_quadratic_extension"])
    restrict = {bits(binary_polynomial(i,K)(theta)): i for i in range(Q)}
    scalar_labels = [v for v, in struct.iter_unpack("<I", labels())]
    index = {label: i for i, label in enumerate(scalar_labels)}
    linear, quartic = Counter(), Counter()
    split = 0
    for member in pencil(forms):
        factors = member.factor()[1]
        split += all(f.degree() == 1 for f,_ in factors)
        for f,e in factors:
            if f.degree() == 1:
                a = f[0]
                s, m = restrict[bits(a+a**Q)], restrict[bits(a**(Q+1))]
                linear[index[s*Q + m]] += e
            else:
                require(f.degree() == 2, "unexpected primary fibre degree")
                mask = sum(restrict[bits(c)] << (10*i) for i,c in enumerate(f*conjugate(f)))
                quartic[mask] += e
    raw = gzip.decompress(PRIMARY.read_bytes())
    archived = {int.from_bytes(raw[i:i+6],"little") for i in range(8,len(raw),164)}
    require(split == 543 and sum(linear.values()) == 1086 and len(quartic) == 241 and
            set(quartic.values()) == {2} and set(quartic) == archived, "incorrect literal cubic source")
    ids = sorted(linear)[:20]
    return ids, [(1 << 20) + scalar_labels[i] for i in ids], sorted(quartic)


def subset_sums(values, p):
    sums = np.zeros(1 << len(values), dtype=np.uint32)
    for j,v in enumerate(values):
        size = 1 << j
        sums[size:2*size] = (sums[:size] + int(v)) % p
    return sums


def choose(ids):
    p, q = PRIMES[:2]
    files = DATA/"degree-1229-height-two-radon-36871.bin.gz", SECOND
    first, second = [subset_sums(np.frombuffer(gzip.decompress(f.read_bytes()), dtype="<u2")[ids], h)
                     for f,h in zip(files,(p,q))]
    counts = np.bincount(first, minlength=p)
    starts = np.r_[0,counts.cumsum()]
    order = np.argsort(first,kind="stable")
    edges = [order[starts[i]:starts[i+1]].tolist() for i in range(p)]
    right = second.tolist()
    owner, chosen = [-1]*q, [-1]*p
    owner[0] = chosen[0] = 0
    # The empty subset is prescribed. Match the nonzero residues at p to
    # different nonzero residues at q, taking edges in ascending mask order.
    while True:
        free = [i for i in range(1,p) if chosen[i] < 0]
        if not free:
            break
        distance = [p]*p
        queue = deque(free)
        for i in free:
            distance[i] = 0
        while queue:
            i = queue.popleft()
            for mask in edges[i]:
                other = owner[right[mask]]
                if other > 0 and distance[other] == p:
                    distance[other] = distance[i]+1
                    queue.append(other)

        def augment(i):
            for mask in edges[i]:
                k = right[mask]
                other = owner[k]
                if k and (other < 0 or distance[other] == distance[i]+1 and augment(other)):
                    owner[k], chosen[i] = i,mask
                    return True
            distance[i] = p
            return False

        # Attempt every free vertex before building the next layers.
        require(sum(augment(i) for i in free) > 0, "matching stopped short")
    require(len({right[v] for v in chosen}) == p and all(first[v] == i for i,v in enumerate(chosen)),
            "small-prime subset collision")
    packed = np.asarray(chosen,dtype="<u4").tobytes()
    require(hashlib.sha256(packed).hexdigest() == "6b6a681c6c49e76edb6deb1d5c6e4068b0b4d0042f5a92def019db694e99308c",
            "different deterministic matching")
    return chosen, packed



def check_cofactor(logs, masks):
    def half(values):
        result = [0]
        for e in values:
            result += [(v+e) % COFACTOR for v in result]
        return result
    first, second = half(logs[:10]),half(logs[10:])
    nodes = [(first[m & 1023] + second[m >> 10]) % COFACTOR for m in masks]
    ring = fmpz_mod_poly_ctx(COFACTOR)
    level = [ring([-v,1]) for v in nodes]
    while len(level) > 1:
        level = [level[i]*level[i+1] if i+1 < len(level) else level[i] for i in range(0,len(level),2)]
    product = 1
    for v in level[0].derivative().multipoint_evaluate(nodes):
        product = product*int(v) % COFACTOR
    require(gcd(product,COFACTOR) == 1, "cofactor subset collision")


def reduction(quartic, logs):
    literal = load_json("degree-1229-height-two-seroussi-complement.json")
    places = [int(m,16) for _,_,m in literal["factors"]]
    masks = load_json("degree-1229-height-two-sparse-pencils.json")
    first, = [r for r in masks if (r["u"],r["v"],r["root"],r["j"]) == (6,246,"seroussi",643)]
    p643 = sum(c << (10*i) for i,c in enumerate(first["p"]))
    known = json.loads(gzip.decompress(BANK.read_bytes()))
    keys = sorted(int(row[1],16) for groups in known.values() for _,items in groups for row in items)
    exponents = dict(zip(keys,packed_cofactor(DATA/"degree-1229-seroussi-sextic-cofactor.bin.gz"),strict=True))
    shared, = set(keys).intersection(quartic)
    small = literal["small_label_indices"]
    original = int(load_json("degree-1229-height-two-quartic-cofactor.json")["cofactor_exponent_to_anchor"])
    original += (logs[small[0]]+logs[small[1]])*pow(2,-1,COFACTOR)+logs[small[2]]
    offset = int(load_json("degree-1229-seroussi-cubic-fibre-system.json")["cofactor_offset"])
    total = (2048*original + offset + 2*exponents[shared]) % COFACTOR
    return total, [p643, *places, *(v for v in quartic if v != shared)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,required=True)
    parser.add_argument("--cofactor",type=Path,default=DATA/"degree-1229-height-two-cofactor.h2log")
    args = parser.parse_args()
    ids, polynomials, quartic = source()
    masks, packed = choose(ids)
    logs = cofactor_exponents(args.cofactor)
    check_cofactor([logs[i] for i in ids],masks)
    total, factors = reduction(quartic,logs)
    model, = [r for r in load_json("degree-1229-frobenius-models.json") if r["q"] == Q]
    w0, = [r for r in load_json("degree-1229-height-two-gauss-bridge.json")["elements"] if r["name"] == "W0"]
    inputs = [*model_parameters(model,(6,246)),int(w0["power_basis_hex"],16),
              int(model["sparse_root_hex"]["seroussi"],16),*PRIMES]
    for i,poly in zip(ids,polynomials):
        inputs.extend((poly,logs[i]))
    inputs.extend((total,*factors))
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"masks.bin"
        path.write_bytes(packed)
        run = subprocess.run([args.backend.resolve(),path],check=True,capture_output=True,text=True,
                             input=" ".join(map(str,inputs))+"\n")
    lines = run.stdout.splitlines()
    expected = {(p,2,0) for p in PRIMES} | {(36871,0,115640),(36871,1,177065),(46703,0,15411),(46703,1,46014)}
    found = {tuple(map(int,line.split()[1:])) for line in lines if line.startswith("exception ")}
    require(found == expected and all(f"distinct {p} 36871" in lines for p in PRIMES),
            "incorrect known-prime exceptions")
    print(lines[0])
    print("Full cofactor logarithm of its multiplier to W0",total)
    print("Verified 36871 pairwise primitive quotients and at least 36840 simultaneous primitive triples.")


if __name__ == "__main__":
    main()
