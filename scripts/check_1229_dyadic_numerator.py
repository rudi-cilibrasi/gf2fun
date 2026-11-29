"""Verify two sparse-root quotients, their 215-place reductions, and their complete first halvings."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_sieved_quotients import require
from check_1229_three_place_quotients import field_product
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def irreducible_mask(mask):
    return irreducible(polynomial(mask))


def check_case(data, field_mask, basis, logs, backend, workers):
    row = data["root"]
    field, g = polynomial(field_mask), polynomial(2)
    taps = tuple(row["taps"])
    parameters = {
        (5,555,964): (608, 1, [(1,5),(2,1),(4,1),(64,1),(128,1),(1024,1)], 639),
        (7,575,1030): (919, 0x100009, [(1,1),(10,1),(32,1),(160,1),(1024,1)], 1455),
    }
    shift, denominator, degrees, combined_size = parameters[taps]
    require(shift == row["shift"] and denominator == int(row["denominator"],16), "wrong sparse coordinate")
    code = int(row["normal"],16)
    coord = 0
    for i, value in enumerate(basis):
        if code>>i & 1:
            coord ^= value
    root = polynomial(coord).pow_mod(1<<shift,field)
    numerator = polynomial(int(row["numerator"],16))
    den = polynomial(denominator)
    require(numerator.degree()==1227 and numerator.gcd(den)==1 and
            root*den%field==numerator and
            polynomial(1+(1<<1229)+sum(1<<t for t in taps)).compose_mod(root,field)==0,
            "incorrect reduced quotient or sparse-root equation")
    require(all(root.pow_mod(GROUP//p,field)!=1 for p in PRIMES) and root.pow_mod(KNOWN,field)!=1,
            "incorrect prime-index tests for the sparse root")
    factors = [(int(f,16),m) for f,m in row["factors"]]
    require(sorted((f.bit_length()-1,m) for f,m in factors)==degrees and
            all(irreducible(polynomial(f)) for f,m in factors), "incorrect irreducible factors")
    product = polynomial(1)
    for f,m in factors:
        product *= polynomial(f)**m
    require(product==numerator, "incorrect binary polynomial factorization")
    numerical = Counter({f:m for f,m in factors if f in logs})
    if denominator != 1:
        require(g.pow_mod(logs[denominator],field)==den and gcd(logs[denominator],GROUP)==1,
                "incorrect primitive denominator")
        numerical[denominator] -= 1
    scalar = sum(logs[f]*m for f,m in numerical.items()) % GROUP
    require(scalar==int(row["scalar"]) and gcd(scalar,GROUP)==row["index"]==1 and
            g.pow_mod(scalar,field)==field_product(numerical,field), "invalid full numerical scalar")
    parents = {int(key,16):v for key,v in data["parents"].items()}
    require(parents.keys()=={f for f,m in factors if f not in logs}, "unexpected first-wave parents")
    if backend:
        cmd = subprocess.run([backend.resolve()],input="\n".join(map(str,[field_mask,*parents]))+"\n",
                             text=True,capture_output=True,check=True)
        out = [tuple(map(int,l.split())) for l in cmd.stdout.splitlines()]
        archive = [(p,r["line"],int(f,16),x,y) for p,r in parents.items() for f,x,y in r["children"]]
        require(sorted(out)==sorted(archive), "incorrect pencil or signed source factors")
    child_masks = [int(f,16) for r in parents.values() for f,x,y in r["children"]]
    require(len(child_masks)==len(set(child_masks)), "duplicate first-wave child")
    require(all(workers.map(irreducible_mask, sorted(child_masks, reverse=True), chunksize=2)),
            "reducible first-wave child")
    h1 = g**3+g
    branches = {}
    for p, r in parents.items():
        m = (p.bit_length()-1)//2
        children = [(int(f,16),x,y) for f,x,y in r["children"]]
        profile = {(m,1,0):1025,(m,0,1):4} if m%10==0 else {(m,1,0):5,(m,0,1):4,(5*m,1,0):204}
        require(Counter((f.bit_length()-1,x,y) for f,x,y in children)==profile, "incorrect factor degrees")
        branch = {}
        for f,x,y in children:
            branch[f] = x-1024*y
        require(polynomial(p).pow_mod(1024,field)==h1.pow_mod(1024*m,field)*field_product(branch,field)%field,
                "incorrect coefficient-norm identity")
        branches[p] = branch
    normalized_offsets = [0, scalar]
    for name, selected, n in [("large",{max(parents)},215),("all",set(parents),combined_size)]:
        terms = Counter({p:1024 for p in parents if p not in selected})
        for p in selected:
            terms.update(branches[p])
        msum = sum((p.bit_length()-1)//2 for p in selected)
        e = 1024*(scalar+msum*(logs[2]+2*logs[3])) % GROUP
        receipt = data[name]
        require(len(terms)==receipt["support"]==n and receipt["zero"]==0 and
                all(terms.values()) and int(receipt["offset"])==e and
                gcd(e,GROUP)==receipt["index"]==1 and
                root.pow_mod(1024,field)==g.pow_mod(e,field)*field_product(terms,field)%field,
                "incorrect signed sparse-root product")
        normalized_offsets.append(e*pow(1024,-1,GROUP)%GROUP)
    require(all(gcd(u-v,GROUP)==1 for i,u in enumerate(normalized_offsets)
                for v in normalized_offsets[:i]), "a normalized product quotient is imprimitive")
    print(f"{taps} verified all three parent equations and the 215- and {combined_size}-place whole-root equations.",
          flush=True)


def check(backend=None, jobs=4):
    with gzip.open(DATA/"degree-1229-dyadic-numerator.json.gz","rt") as stream:
        cases=json.load(stream)
    require(len(cases)==2 and {tuple(r["root"]["taps"]) for r in cases}=={(5,555,964),(7,575,1030)},
            "wrong sparse roots")
    model = next(x for x in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if x["q"]==1024)
    field_mask = int(model["modulus_hex"],16)
    power = polynomial(int(model["period_hex"],16))
    field = polynomial(field_mask)
    basis = []
    for _ in range(1229):
        basis.append(mask_of(power))
        power = power*power%field
    logs = full_logarithms()
    require(jobs>=1, "positive worker count required")
    with ProcessPoolExecutor(max_workers=jobs) as workers:
        for case in cases:
            check_case(case,field_mask,basis,logs,backend,workers)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend",type=Path,help="compiled check_1229_dyadic_quinary_sources.cpp")
    cli.add_argument("--jobs",type=int,default=4,help="workers for independent FLINT irreducibility checks")
    args=cli.parse_args()
    check(args.backend,args.jobs)
