"""Verify low-height quadratic primitivity transfers for the degree-1229 sparse census.

Compile the adjacent C++17 backend with -O3 -fopenmp -lntl -lgmp. Without
--backend, check the archived indices, coverage, minima and every winning
polynomial independently in its original degree-1229 field.
"""
import argparse
import base64
from collections import Counter
import csv
from functools import cache
import gzip
from hashlib import sha256
import io
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_cubic_constant_descent import field_context
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP,N
from check_factor_base import DATA,polynomial
from check_1229_seroussi_circle_lifts import circle_order_index

J = (1,3,5,7,9)
Q = GROUP+2


def reciprocal(t):
    return tuple(N-i for i in reversed(t))


def representative(t):
    return min(t,reciprocal(t))


@cache
def odd_tests(low):
    """Power-sum traces of beta^(-j) from the nine low polynomial coefficients."""
    sums = [0]*10
    for j in range(1,10):
        v = ((low >> j)&1) * (j%2)
        for k in range(1,j):
            if (low>>k)&1: v ^= sums[j-k]
        sums[j] = v
    return tuple(j for j in J if sums[j])


def charts(t):
    # d_i are the i-th Hasse derivatives of P at 1 for i=1,2,3.
    d1 = d2 = d3 = value = derivative = 0
    roots = (1,2,3)  # 1, omega, omega^2 as polynomial-basis bit masks.
    for e in (0,*t,N):
        d1 ^= e&1
        d2 ^= (e>>1)&1
        d3 ^= (e&3)==3
        value ^= roots[e%3]
        if e&1: derivative ^= roots[(e-1)%3]
    require(value != 0, "input has a quadratic factor")
    trace = bool(derivative and (1+roots.index(derivative)-roots.index(value))%3)
    return ((d1 & d2)^d3) + 2*(1 in t) + 4*trace


def encoded(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows).encode()


def run(backend,mode,rows,header=b""):
    return subprocess.run([backend,mode],input=header+encoded(rows),stdout=subprocess.PIPE,check=True).stdout


def independently_verify(record,primes):
    a,b,c,j,mode = record["input"]
    mod = (1<<N)+1+(1<<a)+(1<<b)+(1<<c)
    field, ring = field_context(N,mod)
    beta,Y = field.gen(),ring.gen()
    if j>0:
        circle_trace = beta**j
        if mode < 2:
            A,B = circle_trace, field.one()
        else:
            A,B = beta**((j+1)//2),beta
    else:
        A,B = beta*beta+1,beta
        if j == -2: A += beta
        circle_trace = A*A/B
    require(circle_order_index(circle_trace,Q,primes) == 1, "winner has a deficient circle component")
    equation = Y*Y+Y*ring([A])+ring([B])
    if mode==1: equation = (Y+1)**2+(Y+1)*ring([A])+ring([B])
    mask = int(record["polynomial_hex"],16)
    require(mask.bit_length()==2*N+1 and mask.bit_count()==record["weight"] and
            ring(list(map(int,polynomial(mask)))) % equation == 0, "actual extremal polynomial differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="compiled adjacent C++17 source")
    parser.add_argument("--order-output",type=Path,help="reuse a completed native orders transcript")
    args = parser.parse_args()
    backend = args.backend.resolve() if args.backend else None
    data = json.loads(gzip.decompress((DATA/"degree-1229-short-quadratic-lifts.json.gz").read_bytes()))
    primes = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(primes[:2]==[3,2459] and all(gcd(j,GROUP)==1 for j in J), "incorrect exponent setting")
    prime_header = encoded([primes])
    raw = gzip.decompress(SUPPORTS.read_bytes())
    require(sha256(raw).hexdigest()==SUPPORT_DIGEST, "incorrect support digest")
    monomials = {j:[] for j in J}
    families = []
    exceptions = set()
    counts = Counter()
    for item in csv.DictReader(io.StringIO(raw.decode("ascii"))):
        t = tuple(int(item[k]) for k in "abc")
        if int(item["missing_mask"]): exceptions.add(t)
        for taps in (t,reciprocal(t)):
            low = sum(1<<e for e in taps if e<=9)
            for j in odd_tests(low): monomials[j].append((*taps,j))
            v = charts(taps)
            if v:
                families.append((*taps,v))
                for k in range(3): counts[k] += (v>>k)&1
    require([counts[k] for k in range(3)] == [373680,1203,302892], "wrong genus-one and genus-zero counts")
    inputs = sorted(row for rows in monomials.values() for row in rows)
    codes = base64.b64decode(data["ordered_indices"],validate=True)
    indices = {r:(1,3,2459,7377)[code] for r,code in zip(inputs,codes,strict=True)}
    if args.order_output:
        observed = args.order_output.read_bytes()
    elif backend:
        observed = run(backend,"orders",inputs,prime_header)
    else:
        observed = None
    if observed is not None:
        require(list(map(int,observed.splitlines())) == list(indices.values()), "circle indices differ")
    hists = [
        {1:814,3:388,7377:1},{1:1954,3:957,2459:1},{1:1706,3:837,2459:1},
        {1:1871,3:955,2459:1},{1:2889,3:1457,2459:1,7377:1},
    ]
    covered = set()
    winner = {tuple(r["input"]):r["weight"] for r in data["witnesses"]}
    for j,counts,expected in zip(J,hists,(814,2217,3204,4288,5624),strict=True):
        rows = monomials[j]
        require(Counter(indices[t] for t in rows)==counts, "monomial counts differ")
        covered |= {representative(t[:3]) for t in rows if indices[t]==1}
        require(len(covered)==expected, "unexpected reciprocal coverage")
        if j<5: continue
        packed = base64.b64decode(data["monomial_weights"][str(j)],validate=True)
        require(len(packed)==6*len(rows), "truncated monomial weights")
        ws = [tuple(int.from_bytes(packed[6*i+2*k:6*i+2*k+2],"little") for k in range(3))
              for i in range(len(rows))]
        if backend:
            require(run(backend,"monomial",rows)==encoded(ws), "monomial polynomials differ")
        for k in range(3):
            best = sorted((v[k],(*t,k)) for t,v in zip(rows,ws) if indices[t]==1)
            require(best[0][0]<best[1][0] and winner.get(best[0][1])==best[0][0], "wrong monomial minimum")
    low = {tuple(r[:4]):(r[4],r[5]) for r in data["genus_rows"]}
    require(len(low)==935, "wrong low-weight genus-one catalogue")
    if backend:
        scan = run(backend,"quadratic",families)
        require(sha256(scan).hexdigest()==data["quartic_output_digest"], "quadratic norm output differs")
        actual = {}
        for r,line in zip(families,scan.splitlines(),strict=True):
            ws = list(map(int,line.split()))
            require(len(ws)==3 and all(bool(z)==bool(r[-1]&(1<<i)) for i,z in enumerate(ws)),
                    "quadratic weights disagree with trace filter")
            for i in (0,2):
                if 0<ws[i]<=850: actual[(*r[:3],i)] = ws[i]
        require(actual=={t:v for t,(v,_) in low.items()}, "incorrect filtered genus-one minima")
        query = [(*t[:3],-1 if t[-1]==0 else -2) for t in low]
        values = run(backend,"orders",query,prime_header)
        require(list(map(int,values.splitlines()))==[p for _,p in low.values()], "genus-one circle orders differ")
    for j,expected in ((0,{1:602,3:263,7377:1}),(2,{1:52,3:17})):
        require(Counter(p for t,(v,p) in low.items() if t[-1]==j)==expected, "wrong genus-one indices")
        best = sorted((v,t) for t,(v,p) in low.items() if t[-1]==j and p==1)
        require(best[0][0]<best[1][0] and
                winner.get((*best[0][1][:3],-1 if j==0 else -2,2))==best[0][0], "incorrect genus-one minimum")
    covered |= {representative(t[:3]) for t,(v,p) in low.items() if p==1}
    require(len(covered)==6199 and not covered.intersection(exceptions), "incorrect final coverage")
    if backend:
        t = (3,9,768)
        vals = run(backend,"monomial",[(*t,j) for j in range(-1023,1024,2)])
        require(sha256(vals).hexdigest()==data["record_odd_sha256"], "signed exponent frontier changed")
        weights = [int(v.split()[2]) for v in vals.splitlines()]
        require(weights.count(0)==1024-99 and min(w for w in weights if w)==153 and weights.count(153)==1,
                "unexpected candidate minimum")
        rows = [(*t,*cs,*([9999]*(3-k))) for k in (1,2,3) for cs in combinations(range(-16,17),k)]
        vals = run(backend,"laurent",rows)
        ws = list(map(int,vals.splitlines()))
        require(sha256(vals).hexdigest()==data["record_laurent_sha256"] and len(ws)==6017 and
                ws.count(0)==6017-2868 and min(w for w in ws if w)==153 and ws.count(153)==1,
                "unexpected Laurent trace frontier")
    for record in data["witnesses"]: independently_verify(record,primes)
    require(len(winner)==12, "incorrect number of extremal certificates")
    print("Five small monomial exponents cover 5,624 reciprocal pairs. The two genus-one charts add 575.")
    print("All 6,199 reciprocal pairs pass four known prime tests; twelve extremal polynomials verified.")


if __name__=="__main__":
    main()
