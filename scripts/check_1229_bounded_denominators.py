"""Verify sharp bounded-denominator heights for the degree-1229 sparse-root census."""

import argparse
from functools import cache
import csv
import gzip
import hashlib
import json
from math import gcd
import os
from pathlib import Path
import subprocess

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_sieved_quotients import require
from check_1229_sparse_frobenius import SUPPORTS
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-bounded-denominators.json"
DEGREE = 1229


@cache
def factors(mask):
    return [(mask_of(f), int(m)) for f, m in polynomial(mask).factor()[1]]


def classes(b):
    parts = factors(b)
    yield "all"
    if all(20 % (f.bit_length()-1) == 0 for f, _ in parts):
        yield "smooth"
        if len(parts) == 1 and parts[0][1] == 1:
            yield "irreducible"


def aggregate(rows):
    tables = {c: [None]*21 for c in ("all", "smooth", "irreducible")}
    for _, _, b, a_degree in rows:
        b_degree = b.bit_length()-1
        for cls in classes(b):
            for k in range(b_degree, 21):
                old = tables[cls][k]
                if old is None or old > a_degree:
                    tables[cls][k] = a_degree
    for cls, values in tables.items():
        for k, value in enumerate(values):
            if cls == "irreducible" and k == 0:
                require(value is None, "no irreducible denominator of degree zero")
            else:
                require(value <= 1228-k-22, "outside the completeness threshold")
    return tables


def digest(rows):
    payload = "".join(" ".join(map(str,r))+"\n" for r in sorted(rows))
    return hashlib.sha256(payload.encode()).hexdigest()


def check_witness(row, field, basis, primary, full):
    i, shift = row["orientation"], row["shift"]
    code = int(row["normal"], 16)
    require(0 <= shift < DEGREE and code.bit_length() <= DEGREE, "incorrect witness dimensions")
    root = 0
    for j, v in enumerate(basis):
        if code >> j & 1:
            root ^= v
    root = polynomial(root).pow_mod(1 << shift, field)
    taus = primary[i//2]
    taps = taus if i % 2 == 0 else [DEGREE-t for t in reversed(taus)]
    require(taps == row["taps"] and
            polynomial((1 << DEGREE)+1+sum(1 << t for t in taps)).compose_mod(root,field)==0,
            "incorrect sparse root")
    b, a = (int(row[k],16) for k in ("denominator", "numerator"))
    require(polynomial(b)*root%field == polynomial(a) and gcd_poly(a,b) == 1, "incorrect reduced quotient")
    require(sorted((f.bit_length()-1,m) for f,m in factors(a)) ==
            sorted(tuple(e) for e in row["numerator_factors"]), "incorrect numerator factor degrees")
    require(sorted((hex(f),m) for f,m in factors(b)) ==
            sorted(tuple(e) for e in row["denominator_factors"]), "incorrect denominator factors")
    if "log" in row:
        e = sum(m*full[f] for f,m in factors(b))%GROUP
        require(str(e) == row["log"] and gcd(e,GROUP) == row["index"] and
                polynomial(2).pow_mod(e,field) == polynomial(b), "incorrect numerical denominator")


def gcd_poly(a,b):
    return mask_of(polynomial(a).gcd(polynomial(b)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", type=Path, help="compiled check_1229_bounded_denominators.cpp")
    cli.add_argument("--coordinates", type=Path, help="raw output of check_1229_common_roots.py")
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    require(bool(args.backend)==bool(args.coordinates) and args.jobs>=1, "specify both exhaustive replay paths")
    data = json.loads(ARCHIVE.read_text())
    model = next(r for r in json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
                 if r["q"]==1024)
    field_mask, period = (int(model[k],16) for k in ("modulus_hex","period_hex"))
    field = polynomial(field_mask)
    a, basis = polynomial(period), []
    for _ in range(DEGREE):
        basis.append(mask_of(a))
        a = a*a%field
    with gzip.open(SUPPORTS, "rt") as stream:
        primary = [[int(r[k]) for k in ("a","b","c")] for r in csv.DictReader(stream)]
    full=full_logarithms()
    for r in data["witnesses"]:
        check_witness(r, field, basis, primary, full)
    print("Verified the extremal reduced quotients in the common sparse-root field.")
    if args.backend:
        report = json.loads((DATA/"degree-1229-common-root-coordinates.json").read_text())
        with args.coordinates.open("rb") as raw:
            require(hashlib.file_digest(raw,"sha256").hexdigest()==report["sha256"], "wrong coordinate census")
        run=subprocess.run([args.backend.resolve(),args.coordinates.resolve()],input=f"{field_mask} {period}\n",
                           text=True,capture_output=True,check=True,
                           env={**os.environ,"OMP_NUM_THREADS":str(args.jobs)})
        rows=[tuple(map(int,l.split())) for l in run.stdout.splitlines()]
        require(len(rows)==data["candidates"] and digest(rows)==data["digest"] and
                aggregate(rows)==data["tables"], "incorrect exhaustive shortlist or degree profile")
        for r in data["witnesses"]:
            b,ad=int(r["denominator"],16),int(r["numerator"],16).bit_length()-1
            require([(i,j,f) for i,j,f,h in rows if h==ad and r["class"] in classes(f)]==
                    [(r["orientation"],r["shift"],b)], "extremal witness is not unique")
        print(len(rows),"shortlisted approximants. Minimum numerator degree by denominator class:",
              {c:v[-1] for c,v in data["tables"].items()})


if __name__ == "__main__":
    main()
