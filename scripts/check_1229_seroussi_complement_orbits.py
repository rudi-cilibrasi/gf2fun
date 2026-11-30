"""Search every 20-factor Seroussi complement against the cofactor reference orbits.

Build check_1229_seroussi_complement_orbits.cpp as /tmp/complements and
check_1229_height_two_norm_pairs.cpp as /tmp/norm-bank, both with C++17,
-O3 -march=native -fopenmp and -lntl -lgmp after the source. From a clean clone:

    OMP_NUM_THREADS=2 python scripts/check_1229_seroussi_complement_orbits.py --backend /tmp/complements --generator /tmp/norm-bank

Alternatively, supply --signed-bank SIGNED --cubic-bank PROJECTIONS from the
(6,246) norm and cubic replays. Both input digests are checked.
Requires CPython 3.11, NumPy, SymPy and python-flint 0.9.0.
"""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_cubic_census import circle_logs
from check_1229_height_two_norm_pairs import labels, load_json, model_parameters, norm_banks, require, valid
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_translated_circles import model, scalar_table
from check_1229_seroussi_additive_fibres import reduction, source
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_1229_seroussi_sextic_quartics import BANK, packed_cofactor
from check_degree_1229 import COFACTOR, KNOWN
from check_factor_base import DATA


def split_fibres():
    """Enumerate the roots of (689+205t)X²+(1+609t)X+(932+t) over F_(1024²)."""
    _, mul, sq, inv, _ = scalar_table()
    q = 1024

    def product(x, y):
        a, b = x % q, x // q
        c, d = y % q, y // q
        return (mul[a,c] ^ mul[246,mul[b,d]]) | ((mul[a^b,c^d] ^ mul[a,c]) << 10)

    def square(x):
        high = sq[x // q]
        return (sq[x % q] ^ mul[246,high]) | (high << 10)

    def conjugate(x):
        return x ^ (x >> 10)

    def norm(x):
        return product(x,conjugate(x))

    def inverse(x):
        return product(inv[norm(x)],conjugate(x))

    index = np.full(q*q,-1,dtype=np.int32)
    label_values = np.frombuffer(labels(),dtype="<u4")
    index[label_values] = np.arange(len(label_values))

    def label(x):
        result = index[(x >> 10)*q + norm(x)]
        require(np.all(result >= 0), "missing scalar label")
        return result

    elements = np.arange(q*q,dtype=np.int32)
    roots = np.full(q*q,-1,dtype=np.int32)
    np.maximum.at(roots, square(elements)^elements, elements)
    t = elements[elements <= conjugate(elements)]
    a, b, c = 689^product(t,205), 1^product(t,609), 932^t
    rows = []

    def record(i, z, w=None):
        def evaluation(x):
            return product(a[i],square(x)) ^ product(b[i],x) ^ c[i]
        require(not np.any(evaluation(z)), "invalid first root")
        if w is None:
            second = np.full_like(z,len(label_values))
        else:
            require(not np.any(evaluation(w)), "invalid second root")
            second = label(w)
        rows.append(np.stack((t[i],label(z),second),axis=1))

    i, = np.nonzero((a == 0) & (b != 0))
    record(i,product(c[i],inverse(b[i])))
    i, = np.nonzero((a != 0) & (b == 0))
    z = product(c[i],inverse(a[i]))
    for _ in range(19):
        z = square(z)
    record(i,z,z)
    i, = np.nonzero((a != 0) & (b != 0))
    s = product(b[i],inverse(a[i]))
    y = roots[product(product(c[i],inverse(a[i])), inverse(square(s)))]
    good = y >= 0
    z = product(s[good],y[good])
    record(i[good],z,z^s[good])
    records = np.vstack(rows)
    packed = records[np.argsort(records[:,0])].astype("<u4").tobytes()
    require(len(records) == 262656 and hashlib.sha256(packed).hexdigest() ==
            "802e993347f4fa8f6475c5b50eb9a39e101f72ec6abea14a3271063f1e313338", "split fibre mismatch")
    return packed


def reference_inputs(field):
    ids, _, quartics = source()
    logs = cofactor_exponents(DATA/"degree-1229-height-two-cofactor.h2log")
    total, _ = reduction(quartics,logs)
    records = json.loads(gzip.decompress(BANK.read_bytes()))
    rows = [r for group in records.values() for _, items in group for r in items]
    keys = sorted(int(r[1],16) for r in rows)
    exponents = dict(zip(keys,packed_cofactor(DATA/"degree-1229-seroussi-sextic-cofactor.bin.gz"),strict=True))
    shared, = set(quartics).intersection(keys)
    offset = int(load_json("degree-1229-seroussi-cubic-fibre-system.json")["cofactor_offset"])
    primary = gzip.decompress(PRIMARY.read_bytes())
    literal = load_json("degree-1229-seroussi-sextic-pencils.json")["cubic"]
    coordinates = [int(literal["target_coordinate"],16)]
    coordinates.extend(int.from_bytes(primary[i+6:i+160],"little") for i in range(8,len(primary),164))
    coordinates.extend(int(r[-1],16) for r in rows)
    require(len(coordinates) == 806, "unexpected number of literal place norms")
    return [int(field["modulus_hex"],16), int(field["period_hex"],16), KNOWN,
            int(field["sparse_root_hex"]["seroussi"],16), *ids,
            offset,(offset+2*exponents[shared]) % COFACTOR,total,*coordinates]


def banks(args, work, field):
    scalar = load_json("degree-1229-height-two-norm-pairs.json")
    cubic = load_json("degree-1229-height-two-cubic-census.json")
    signed, projected = args.signed_bank, args.cubic_bank
    if args.generator:
        generator = args.generator.resolve()
        _, signed = norm_banks(generator,work,field,labels(),scalar,os.environ)
        raw = gzip.decompress((DATA/"degree-1229-height-two-radon-36871.bin.gz").read_bytes())
        keys, _ = circle_logs(np.frombuffer(raw,dtype="<u2"),36871,model())
        np.asarray(keys,dtype="<u4").tofile(work/"cubic-keys")
        projected = work/"projections"
        subprocess.run([generator,"--cubics",work/"cubic-keys",work/"coordinates",projected],check=True,
                       text=True,input=" ".join(map(str,model_parameters(field,(6,246))))+"\n")
    require(valid(signed,1049600*312,scalar["sha256"]["signed"]), "signed scalar bank mismatch")
    require(valid(projected,349867*312,cubic["cubic_projections_sha256"]), "projected cubic bank mismatch")
    return signed, projected


def main():
    parser = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--backend",type=Path,required=True)
    parser.add_argument("--generator",type=Path)
    parser.add_argument("--signed-bank",type=Path)
    parser.add_argument("--cubic-bank",type=Path)
    args = parser.parse_args()
    if bool(args.signed_bank) != bool(args.cubic_bank) or bool(args.generator) == bool(args.signed_bank):
        parser.error("supply --generator or both bank paths")
    field, = [r for r in load_json("degree-1229-frobenius-models.json") if r["q"] == 1024]
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        signed, projected = banks(args,work,field)
        (work/"split").write_bytes(split_fibres())
        data = reference_inputs(field)
        subprocess.run([args.backend.resolve(),signed,projected,work/"split"],check=True,
                       text=True,input=" ".join(map(str,data))+"\n")


if __name__ == "__main__":
    main()
