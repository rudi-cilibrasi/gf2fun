"""Verify or query the minimum geometric genus allowing both parities of Laurent exponents."""
import argparse
import csv
import gzip
import io
import json
import statistics
import struct
import subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path

from check_1229_minimum_mixed_genus import charts_for
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_degree_1229 import N
from check_factor_base import DATA
from check_quadratic_elliptic_shapes import geometric_genus


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",type=Path,help="compiled check_1229_minimum_mixed_genus.cpp")
    parser.add_argument("--lookup",type=int,nargs=3, metavar=("A","B","C"))
    args=parser.parse_args()
    raw=gzip.decompress(SUPPORTS.read_bytes())
    require(sha256(raw).hexdigest()==SUPPORT_DIGEST,"wrong irreducible census")
    count=319583
    values=struct.unpack(f"<{count}H",gzip.decompress((DATA/"degree-1229-minimum-quadratic-genus.bin.gz").read_bytes()))
    mixed=struct.unpack(f"<{count}H",gzip.decompress((DATA/"degree-1229-minimum-mixed-genus.bin.gz").read_bytes()))
    if args.replay:
        replay=subprocess.run([str(args.replay.resolve()),"--all-parities"],input=raw,
                              stdout=subprocess.PIPE,check=True)
        for line,wanted in zip(replay.stdout.splitlines(),values,strict=True):
            value,disconnected=map(int,line.split())
            require(value==wanted and not disconnected,"incorrect minimum or disconnected chart")
    previous=json.loads((DATA/"degree-1229-quadratic-curve-census.json").read_text())
    known={tuple(row["taps"]):0 for row in previous["roots"]}
    positive=json.loads((DATA/"degree-1229-quadratic-mixed-genera.json").read_text())
    same=json.loads((DATA/"degree-1229-quadratic-elliptic-shapes.json").read_text())
    for row in positive["census"]["1"]["irreducibles"]+same["irreducibles"]:
        known.setdefault(tuple(row["taps"]),1)
    query=None
    if args.lookup:
        t=tuple(sorted(args.lookup))
        if not 0<t[0]<t[1]<t[2]<N:
            parser.error("expected three distinct interior taps")
        query=min(t,tuple(N-i for i in reversed(t)))
    found=False
    missing=[]
    lows={}
    for i,(row,g,h) in enumerate(zip(csv.DictReader(io.StringIO(raw.decode())),values,mixed,strict=True)):
        taps=tuple(int(row[k]) for k in "abc")
        require(0<=g<=h,"all-parity minimum exceeds mixed minimum")
        if g<=1:
            lows[taps]=g
        if int(row["missing_mask"]):
            missing.append(g)
        if i%991==0 or g<=1 or query==taps:
            tested=[(geometric_genus(d,s,t),(d,s,t,u,v)) for d,s,t,u,v in charts_for(taps)]
            require(min(value for value,chart in tested)==g,f"independent conductor differs at {taps}")
            if query==taps:
                found=True
                print(taps,"minimum",g,"minimizing (d,s,t,u,v)",sorted({z for value,z in tested if value==g}))
    if query and not found:
        parser.error("this support is absent from the irreducible archive")
    require(lows==known and min(missing)==51, "low-genus sets or first prime-index failure differ")
    hist=Counter(values)
    require([hist[i] for i in range(3)]==[33,26,54] and max(values)==612
            and statistics.median(values)==162 and sum(g<h for g,h in zip(values,mixed))==122159,
            "incorrect genus distribution")
    require(sum(c for g,c in hist.items() if g<=50)==20749,"incorrect threshold count")
    print(f"319,583 reciprocal pairs. Median 162, maximum 612 at {hist[612]} pairs.")
    print("All 20,749 pairs of minimum genus at most 50 pass the known prime-index tests.")


if __name__=="__main__":
    main()
