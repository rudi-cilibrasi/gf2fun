"""Compare the (6,285) coordinate norm against the signed (6,246) norms.

Build --generator and --scanner as in check_1229_height_two_norm_pairs.py.
Build --field-backend with c++ -O3 scripts/check_1229_height_two_norm_bank.cpp -lntl.
Example: python scripts/check_1229_height_two_285_bridge.py --generator /tmp/norm-bank
--scanner /tmp/norm-orbits --field-backend /tmp/check-norm --work-dir /tmp/bridge285
(the example is one command). Supply --bank-dir to reuse a verified public norm bank.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

from check_1229_height_two_285_rank import NORM_COORDINATE, primary_powers
from check_1229_height_two_norm_pairs import (CERTIFICATE, CYCLOTOMIC, N, Q, SIZE, WIDTH, canonical,
                                              labels, load_json, norm_banks, require, scan)
from check_1229_quartic_norm_logs import power_basis
from check_degree_1229 import COFACTOR, KNOWN
from check_factor_base import polynomial


def image(mask, field):
    modulus = polynomial(int(field["modulus_hex"],16))
    period = polynomial(int(field["period_hex"],16))
    convert,_ = power_basis(period,modulus)
    universal = polynomial(2)+polynomial(1<<(2*N))
    generator = polynomial(convert(2)).compose_mod(universal,CYCLOTOMIC)
    require(modulus.compose_mod(generator,CYCLOTOMIC)==0,"wrong binary generator embedding")
    value = polynomial(mask).compose_mod(generator,CYCLOTOMIC).pow_mod(KNOWN,CYCLOTOMIC)
    require(value!=1 and value.pow_mod(COFACTOR,CYCLOTOMIC)==1,"wrong cofactor projection")
    return value


def orbit(value):
    words=set()
    start=value
    for _ in range(N):
        words.add(canonical(value).to_bytes(WIDTH,"little"))
        value=value*value%CYCLOTOMIC
    require(value==start and len(words)==N,"incomplete Frobenius orbit")
    return words


def check(args):
    primary_powers(args.field_backend)
    work=args.work_dir
    work.mkdir(parents=True,exist_ok=True)
    bank=args.bank_dir or work/"bank"
    bank.mkdir(parents=True,exist_ok=True)
    cert=json.loads(CERTIFICATE.read_text())
    require(cert["model"]==[6,246] and cert["norm_count"]==SIZE,"incorrect reference model")
    data=labels()
    require(hashlib.sha256(data).hexdigest()==cert["sha256"]["labels"],"incorrect label bank")
    field,=[r for r in load_json("degree-1229-frobenius-models.json") if r["q"]==Q]
    env=dict(os.environ,OMP_NUM_THREADS=str(args.threads))
    positive,signed=norm_banks(args.generator.resolve(),bank,field,data,cert,env)
    target=image(NORM_COORDINATE,field)
    w0,=[r for r in load_json("degree-1229-height-two-gauss-bridge.json")["elements"] if r["name"]=="W0"]
    needles=[orbit(target),orbit(image(int(w0["power_basis_hex"],16),field))]
    hits=[[],[]]
    with signed.open("rb") as stream:
        for j in range(2*SIZE):
            value=stream.read(WIDTH)
            for i,words in enumerate(needles):
                if value in words:
                    hits[i].append(j)
        require(not stream.read(1),"trailing signed bank data")
    require(hits==[[],[0,525942]],"unexpected single norm or failed anchor controls")
    print("No signed single norm matches the target. Both (6,246) anchor controls passed.",flush=True)
    inverse=target.xgcd(CYCLOTOMIC)[1]%CYCLOTOMIC
    scan(args.scanner.resolve(),work,positive,signed,{"w285":target,"inverse-w285":inverse},
         [("w285",7,5,17),("inverse-w285",17,683,3)],env)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for option in ("generator","scanner","field-backend","work-dir"):
        p.add_argument("--"+option,type=Path,required=True)
    p.add_argument("--bank-dir",type=Path)
    p.add_argument("--threads",type=int,default=4)
    args=p.parse_args()
    if args.threads<1:
        p.error("--threads must be positive")
    check(args)
