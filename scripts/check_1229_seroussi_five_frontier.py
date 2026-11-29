"""Reconstruct the Seroussi 40/20/4 descent and verify the last line indices in the original model."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess

from check_1229_factor_base_orders import read_table
from check_1229_norm_height import sparse_root
from check_1229_simultaneous_root_quotients import ARCHIVE, require
from check_factor_base import DATA, irreducible, polynomial


Q = 1024
SECOND = DATA / "degree-1229-seroussi-five-second.bin.gz"
THIRD = DATA / "degree-1229-seroussi-five-last.bin.gz"
SUMMARY = DATA / "degree-1229-seroussi-five-frontier.json"


def seeds(path, count, entry):
    raw = gzip.decompress(path.read_bytes())
    require(len(raw) == 2*count and hashlib.sha256(raw).hexdigest() == entry["sha256"], "incorrect line-index archive")
    result = [i for i, in struct.iter_unpack("<H", raw)]
    require(min(result) > 0 and max(result) == entry["max_line"], "incorrect line-index range")
    return result


def command(backend, mode, field, rows):
    text = f"{field}\n" + "".join(f"{p} {line}\n" for p,line in rows)
    proc = subprocess.run([str(backend),mode], input=text, text=True, capture_output=True, check=True)
    return [tuple(map(int,line.split())) for line in proc.stdout.splitlines()]


def expansions(backend, field, jobs):
    edges = {p:{} for p,line in jobs}
    for p,c,a,b in command(backend, "expand-lines", field, jobs):
        require(p in edges and c not in edges[p] and c.bit_length()-1 == (p.bit_length()-1)//2 and
                (a,b) in ((1,0),(0,1)), "incorrect source or cofactor edge")
        edges[p][c] = a-Q*b
    require(all(Counter(row.values()) == {1:1025,-Q:4} for row in edges.values()), "incomplete degree halving")
    return edges


def verify(args):
    meta = json.loads(SUMMARY.read_text())
    raw = json.loads(ARCHIVE.read_text())["three_place"]["seroussi"]
    field, _ = read_table()
    modulus = polynomial(field)
    root = sparse_root("seroussi",modulus)
    parents = [int(p,16) for p in raw["places"]]
    a,b,d = map(polynomial,parents)
    require(all(irreducible(p) for p in (a,b,d)) and [p.degree() for p in (a,b,d)] == [800,80,400]
            and (root*root*b*d-a)%modulus == 0, "initial Seroussi identity failed")
    backend = args.backend.resolve()
    initial = expansions(backend, field, list(zip(parents, raw["lines"], strict=True)))
    signs = dict(zip(parents,[1,-1,-1],strict=True))
    level1 = {}
    h1 = 0
    for p,edges in initial.items():
        h1 += signs[p]*Q*((p.bit_length()-1)//2)
        require(level1.keys().isdisjoint(edges), "shared first-level child")
        level1.update({c:signs[p]*e for c,e in edges.items()})
    retain = {p for p in level1 if p.bit_length() == 41}
    higher = sorted(level1.keys()-retain)
    require(len(retain)==1029 and len(higher)==2058, "wrong first-level shape")
    second = seeds(SECOND,len(higher),meta["second"])
    outer = [p for p in higher if p.bit_length()==401]
    require(len(outer)==1029, "wrong number of third-stage groups")
    groups = {p:i for i,p in enumerate(outer)}
    third = seeds(THIRD,1029**2,meta["last"]) if args.last else None
    lo,hi = args.groups
    require(0<=lo<hi<=len(outer), "invalid half-open group interval")
    def work(batch):
        edges = expansions(backend,field,batch)
        checked = []
        if third is not None:
            for p,row in edges.items():
                if p not in groups or not lo<=groups[p]<hi:
                    continue
                start = 1029*groups[p]
                items = list(zip(sorted(row),third[start:start+1029],strict=True))
                out = command(backend,"replay-lines",field,items)
                require(out == [(c,1029,5) for c,step in items], "last pencil does not give the stated bound")
                if args.expand_sample and groups[p] == lo:
                    expansions(backend,field,[items[0]])
                checked.append(groups[p])
        return edges,checked
    seen = set(retain)
    jobs = list(zip(higher,second,strict=True))
    partial = (lo,hi) != (0,len(outer))
    require(third is not None or not partial, "a group interval requires --last")
    if partial:
        jobs = [(p,step) for p,step in jobs if p in groups and lo <= groups[p] < hi]
    counts = Counter({2:len(retain)})
    actual_groups = []
    second_h1 = Q*h1
    last_h1_increment = 0
    with ThreadPoolExecutor(args.workers) as pool:
        for edges,checked in pool.map(work,[jobs[i:i+4] for i in range(0,len(jobs),4)]):
            actual_groups.extend(checked)
            for p,row in edges.items():
                require(seen.isdisjoint(row), "a second-stage child repeats")
                seen.update(row)
                half = (p.bit_length()-1)//2
                counts[half//20] += len(row)
                second_h1 += Q*half*level1[p]
                if half == 200:
                    last_h1_increment += Q*100*level1[p]*sum(row.values())
    if not partial:
        require(dict(counts) == {2:1029,5:1029**2,10:1029**2} and second_h1 == -146698240,
                "wrong second-level signed support or fixed factor")
        print(f"All 2058 unprojected second-stage identities passed. Relative degrees {dict(sorted(counts.items()))}.")
    if third is not None:
        require(sorted(actual_groups)==list(range(lo,hi)), "wrong final group interval")
        require(partial or Q*second_h1+last_h1_increment==815519600640, "wrong final fixed factor")
        print(f"Verified {1029*(hi-lo)} last lines in groups [{lo},{hi}). Their terminal relative degrees divide five.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,required=True,help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--last",action="store_true",help="also verify compact certificates for the last halvings")
    parser.add_argument("--groups",nargs=2,type=int,default=[0,1029],metavar=("START","STOP"))
    parser.add_argument("--expand-sample",action="store_true",help="expand the first last-stage identity in the selected interval")
    args = parser.parse_args()
    require(args.workers>0, "workers must be positive")
    verify(args)


if __name__ == "__main__":
    main()
