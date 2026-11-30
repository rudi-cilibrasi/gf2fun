"""Verify two joint reductions for the thirty binary octics in the q=1024 model.

Run under CPython 3.11 with python-flint 0.9 and SymPy. --powers accepts
the NTL executable built from census_1229_factor_base.cpp. For the optional
original Product incidence replay, use the two executables described in
check_1229_product_quadratic_sector.py.
"""

import argparse
from collections import Counter
import gzip
import json
from math import gcd
from pathlib import Path

from sympy import Matrix

from check_1229_complete_factor_base_logs import full_logarithms, native_powers
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import binary_factors
from check_1229_isogeny_logs import Q, pullback
from check_1229_octic_torus_reduction import encode, linear_combination, pencil, rmod, sector_update
from check_1229_product_quadratic_sector import ARCHIVE as PRODUCT, sector
from check_1229_three_place_quotients import field_product, require
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

ARCHIVE = DATA / "degree-1229-octic-joint-terminal-descent.json"


def pull_row(m, base, field):
    numerator = polynomial(pullback(m))
    degree = m.bit_length()-1
    require(numerator.pow_mod(Q, field) ==
            polynomial(m)*polynomial(10).pow_mod(degree*Q, field) % field, "quintic pullback")
    coeffs = Counter({p: Q*v for p, v in binary_factors(numerator).items()})
    coeffs[m] -= 1
    offset = degree*Q*(base[2]+2*base[3])
    for p in set(base).intersection(coeffs):
        offset -= base[p]*coeffs.pop(p)
    return {p:v for p,v in coeffs.items() if v}, offset % GROUP


def eliminate(rows, octics, field, powers):
    matrix = Matrix([[r.get(m,0) for m in octics] for r, _ in rows])
    determinant = int(matrix.det())
    require(gcd(determinant, GROUP) == 1, "nonunit octic matrix")
    inverse = matrix.inv().applyfunc(rmod)
    solved = {}
    for i,m in enumerate(octics):
        law, rhs = linear_combination(rows, list(inverse.row(i)))
        require({a:e for a,e in law.items() if a in octics} == {m:1}, "residual octic")
        value = field_product(law,field)
        require(value == polynomial(2).pow_mod(rhs,field), "incorrect individual octic product")
        powers.add((mask_of(value),rhs))
        solved[m] = (law,rhs)
    return determinant,solved


def check(data, native=None, raw=None):
    base = full_logarithms()
    field_mask, _ = read_table()
    field = polynomial(field_mask)
    octics = [m for m in range(257,512,2) if irreducible(polynomial(m))]
    require(len(octics) == 30, "incomplete octic list")
    powers = set()
    extra = {int(p,16):int(e,16) for p,e in data["known_octics"].items()}
    require(set(extra) == {0x18b,0x18d} and all(0<=e<GROUP for e in extra.values()),
            "incorrect known octics")
    for m,e in extra.items():
        require(polynomial(2).pow_mod(e,field) == polynomial(m), "wrong starting full logarithm")
        powers.add((m,e))
    rows = []
    for kind, value in data["uniform_rows"]:
        if kind == "cover":
            rows.append(pencil(value,field,base))
        elif kind == "pull":
            rows.append(pull_row(value,base,field))
        elif kind == "individual":
            rows.append(({value:1},extra[value]))
        else:
            raise ValueError("unknown row type")
    d_uniform,uniform = eliminate(rows,octics,field,powers)
    uniform_endpoints = set().union(*(terms.keys()-{t} for t,(terms,_) in uniform.items()))
    require(all(p.bit_length()==41 for p in uniform_endpoints), "unexpected terminal degree")
    # The two octics with known full logs have irreducible pullbacks. Solve these
    # first so the mixed-degree matrix can substitute the fresh degree-40 logs.
    new = {}
    for p,e in extra.items():
        coeffs,rhs = pull_row(p,base,field)
        require(coeffs.pop(p) == -1 and len(coeffs)==1, "octic did not pull back to a single factor")
        (child,weight), = coeffs.items()
        value = (e+rhs)*pow(weight,-1,GROUP)%GROUP
        require(weight==Q and child.bit_length()==41 and polynomial(2).pow_mod(value,field)==polynomial(child),
                "incorrect new degree-forty logarithm")
        powers.add((child,value))
        new[child]=value
    pulls = [pull_row(m,base|new,field) for m in octics]
    parent = {}
    for m,(law,_) in zip(octics,pulls,strict=True):
        for child in octics:
            incidence = law.get(child,0) + int(m==child)
            if incidence:
                require(incidence==Q and child not in parent, "invalid octic preimage graph")
                parent[child] = m
    cycles = set()
    for m in octics:
        path = []
        while m in parent and m not in path:
            path.append(m)
            m = parent[m]
        if m in path:
            cycles.add(frozenset(path[path.index(m):]))
    require(cycles == {frozenset([0x12b]),frozenset([0x171,0x19f,0x1e7,0x1a9])},
            "unexpected isogeny cycles")
    d_mixed,mixed = eliminate(pulls,octics,field,powers)
    require(d_mixed == (Q-1)*(Q**4-1), "cycle determinant")
    mixed_endpoints=set().union(*(law.keys()-{t} for t,(law,_) in mixed.items()))
    require(all(p.bit_length() in (17,41) for p in mixed_endpoints), "unexpected mixed terminal degree")
    product,rhs=linear_combination([mixed[0x12b],mixed[0x1d7]], [1,1])
    require(product.pop(0x12b)==product.pop(0x1d7)==1, "Product octic coefficients")
    scale = Q*pow(Q-1,-1,GROUP) % GROUP
    expected = {0x1b3f1:scale, 0x1f1bf:scale, 0x18361:-Q, 0x19f53:-Q, 0x10148edd571:-Q**2}
    require(product == {m:e%GROUP for m,e in expected.items()} and
            rhs == (8*scale-8*Q*(Q+1))*(base[2]+2*base[3]) % GROUP, "five-place formula")
    target=polynomial(0x12b)*polynomial(0x1d7)
    value=target*field_product(product,field)%field
    require(value==polynomial(2).pow_mod(rhs,field),"incorrect Product pair")
    powers.add((mask_of(value),rhs))
    with gzip.open(PRODUCT,"rt") as stream:
        old=json.load(stream)
    weights={m:5*e for m,e in product.items()}
    ledger={m:0 for m in weights}
    require(set(ledger)=={0x1b3f1,0x1f1bf,0x18361,0x19f53,0x10148edd571}, "Product support")
    if raw:
        dyadic,backend,jobs,temp=raw
        sector(old,field_mask,dyadic,backend,jobs, ledger|{0x12b:-5,0x1d7:-5},temp)
    require(sector_update(ledger,old,weights)==5,"existing numerical substitutions change the five terms")
    if native:
        native_powers(native,field_mask,sorted(powers),1)
    return {
        "uniform_determinant":str(d_uniform), "uniform_count":len(uniform_endpoints),
        "uniform_digest":encode(uniform_endpoints),
        "uniform_unit_offsets":sum(gcd(e,GROUP)==1 for _,e in uniform.values()),
        "mixed_determinant":str(d_mixed),
        "mixed_counts":dict(sorted(Counter(p.bit_length()-1 for p in mixed_endpoints).items())),
        "mixed_digest":encode(mixed_endpoints),
        "mixed_unit_offsets":sum(gcd(e,GROUP)==1 for _,e in mixed.values()),
        "new_individual_logs":{hex(p):[hex(e),gcd(e,GROUP)] for p,e in sorted(new.items())},
        "product_offset":hex(rhs), "product_index":gcd(rhs,GROUP),
        "sector_index":gcd(int(old["exponent"])-5*rhs,GROUP),
        "signed_product":{hex(p):hex(e) for p,e in sorted(product.items())},
        "independent_powers":len(powers),
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--powers",type=Path)
    parser.add_argument("--sector",type=Path)
    parser.add_argument("--dyadic",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--temp-directory",type=Path)
    args=parser.parse_args()
    if bool(args.sector)!=bool(args.dyadic) or args.jobs<1:
        parser.error("specify both sector executables and a positive job count")
    raw=(args.dyadic.resolve(),args.sector.resolve(),args.jobs,args.temp_directory) if args.sector else None
    data=json.loads(ARCHIVE.read_text())
    report=check(data,args.powers,raw)
    require(json.dumps(report,sort_keys=True)==json.dumps(data["summary"],sort_keys=True),"receipt mismatch")
    print(f"Verified all 30 octics on {report['uniform_count']} degree-40 places, "
          f"or on {sum(report['mixed_counts'].values())} mixed places. "
          f"The five-place Product multiplier has index {report['product_index']}.")


if __name__=="__main__":
    main()
