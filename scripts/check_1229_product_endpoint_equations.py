"""Verify the five Product endpoints, two elliptic inputs and six Dickson equations.

Pass the executable compiled from check_1229_dihedral_norms.cpp with NTL,
followed by the directory written by check_1229_complete_real_secants.py
--export. Requires python-flint 0.9, NumPy and SymPy. Use --export to write
each signed full-group equation with all irreducible masks in hexadecimal.
"""

import argparse
import json
import subprocess
import sys
from hashlib import file_digest
from math import gcd
from pathlib import Path

from flint import fq_default_ctx, fq_default_poly_ctx

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import binary_factors
from check_1229_isogeny_logs import pullback
from check_1229_octic_norms import dickson_at, fixed_masks
from check_1229_octic_relations import coefficient_norm
from check_1229_three_place_quotients import field_product, require
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from check_three_point_sparse_pullbacks import mask_polynomial
from period_coordinate import mask_of


RECEIPT = DATA / "degree-1229-product-endpoint-equations.json"
TARGETS = (0x1b3f1, 0x1f1bf, 0x18361, 0x19f53, 0x10148edd571, 0xd, 0x67)
PRIVATE_DEGREES = (868, 5584, 564, 14236, 7428, 13984)
Q = 1024


def calibrated(directory):
    known = fixed_masks()
    seeds = {}
    receipt = json.loads((DATA/"degree-1229-complete-real-secants.json").read_text())["tables"]
    for name, columns in (("individual", 1), ("pairs", 2)):
        path = directory/(name+".txt")
        with path.open("rb") as stream:
            require(file_digest(stream, "sha256").hexdigest() == receipt[name]["sha256"],
                    "incorrect real-secant export")
        with path.open() as stream:
            for row in stream:
                *masks, exponent = map(int, row.split())
                require(len(masks) == columns, "incorrect secant row")
                known.update(masks)
                if columns == 1 and masks[0] in (0xb, 0x61):
                    seeds[masks[0]] = exponent
    require(len(known) == 1377516 and len(seeds) == 2, "incorrect fixed-mask union")
    return known, seeds


def odd_calibrations(data, seeds, field, h):
    g = polynomial(2)
    for seed, exponent in seeds.items():
        require(g.pow_mod(exponent, field) == polynomial(seed), "incorrect sextic or cubic seed")
    inverse = pow(Q, -1, GROUP)
    pair = ((inverse-1)*seeds[0xb]+3*h) % GROUP
    single = (inverse*seeds[0x61]+6*h) % GROUP
    require(binary_factors(polynomial(pullback(0xb))) == {0xb: 1, 0x73: 1, 0x75: 1}
            and pullback(0x61) == 0x57313233 and mask_polynomial(0x57313233).is_irreducible(),
            "wrong low-degree pullback")
    require(pair == int(data["sextic_pair_log"], 16) and single == int(data["degree_30_log"], 16)
            and gcd(pair, GROUP) == gcd(single, GROUP) == 1
            and g.pow_mod(pair, field) == polynomial(0x73)*polynomial(0x75)
            and g.pow_mod(single, field) == polynomial(0x57313233), "incorrect new full exponent")


def graph_variations(data, known):
    rays = {int(k, 16): [int(x, 16) for x in v] for k, v in data["rays"].items()}
    u, v, s, t, d, cubic, sextic = TARGETS
    require(set(rays) == {u,v,s,t,d,0x43,sextic,0x73}, "wrong branch starts")
    tips = {path[-1] for path in rays.values()}
    labels = [m for path in rays.values() for m in path]
    require(len(set(labels)) == len(labels) and known.isdisjoint(labels), "known or overlapping branch")
    degrees = {m.bit_length()-1 for m in known}
    for start, path in rays.items():
        end_degree = path[-1].bit_length()-1
        require(start == path[0] and end_degree > start.bit_length()-1
                and all(d % end_degree for d in degrees), "a ray fails to escape the fixed table")

    inv = pow(Q, -1, GROUP)
    children = {}
    for target in TARGETS:
        val = {m: int(m == target) for m in TARGETS}
        val[0x12b] = Q*(val[u]+val[v])*pow(1-Q,-1,GROUP) % GROUP
        val[0x11d] = Q*val[d]
        val[0x1d7] = Q*(val[0x11d]+val[s]+val[t])
        val[0x139] = Q*val[0x1d7]
        val[0x165] = Q*val[0x139]
        val[0x19f] = Q*val[0x165]*pow(1-Q**4,-1,GROUP) % GROUP
        for parent, child in ((0x1e7,0x19f),(0x1a9,0x1e7),(0x171,0x1a9)):
            val[parent] = Q*val[child]
        val[0x43] = (inv-1)*val[cubic]
        val[0x5b] = Q*val[sextic]
        val[0x6d] = Q*val[0x5b]
        val[0x75] = Q*val[0x6d]
        val[0x73] = -val[0x75]
        val[0xb] = 0
        for path in rays.values():
            for m, n in zip(path, path[1:]):
                val[n] = val[m]*inv % GROUP
        if not children:
            children = {p: binary_factors(polynomial(pullback(p))) for p in val.keys()-tips}
            for path in rays.values():
                require(all(children[m].get(n) == 1 for m,n in zip(path,path[1:])),
                        "invalid ray edge")
            require(set(val) <= set().union(*(set(row) for row in children.values())),
                    "omitted parent of an assigned mask")
        require(all(not (v % GROUP) for p,v in val.items() if p in known), "moved a fixed mask")
        require(all((val[p]-Q*sum(w*val.get(c,0) for c,w in row.items())) % GROUP == 0
                    for p,row in children.items()), "failed finite homogeneous isogeny equation")
        require(all(val[m] % GROUP == int(m == target) for m in TARGETS), "coupled target directions")


def dickson_equations(data, backend, known, base, field, export):
    specs = data["pencils"]
    native = []
    for s in specs:
        j,a,b,c,*matrix = s["pencil"]
        require(1 <= j <= 10 and a > 0 and b > 0 and 0 < c < 16 and len(matrix) == 4
                and all(0 <= x < 16 for x in matrix),
                "invalid additional Dickson parameters")
        mp, mm = (a << j)+b, abs((a << j)-b)
        for m in (mp,mm):
            require(m > 0 and any(n % m == 0 and dickson_at(n//m,c) == 0
                                   for n in (2**20-1,2**20+1)), "source is outside the factor base")
        native.append(" ".join(map(str, [j,a,b,c,*matrix,4,mp,mm])))
    source = "\n".join([str(mask_of(field)),str(len(native)),*native])+"\n"
    result = subprocess.run([backend.resolve(),"pencil-list"],input=source,text=True,
                            stdout=subprocess.PIPE,check=True)
    F = fq_default_ctx(modulus=mask_polynomial(0x13))
    X = fq_default_poly_ctx(F).gen()
    def scalar(mask):
        return F([mask >> i & 1 for i in range(4)])
    laws = {}
    for row in result.stdout.splitlines():
        i,n,*terms = map(int,row.split())
        require(0 <= i < len(specs) and i not in laws and n > 0 and len(terms) > 2*n,
                "invalid native pencil record")
        src = dict(zip(terms[:2*n:2],terms[1:2*n:2]))
        k,*rest = terms[2*n:]
        require(len(rest) == 2*k and set(src) <= base.keys(), "unknown source logarithm")
        compact = dict(zip(rest[::2],rest[1::2]))
        target = int(specs[i]["target"],16)
        j,a,b,c,al,be,ga,de = specs[i]["pencil"]
        q = 1 << j
        require(scalar(al)*scalar(de) != scalar(be)*scalar(ga), "singular projectivity")
        denominator = binary_factors(coefficient_norm(scalar(ga)*X+scalar(de)))
        rhs = sum(base[m]*n for m,n in src.items())
        rhs += 2*min(q*a,b)*sum(base[m]*n for m,n in denominator.items())
        rhs = rhs*pow(q,-1,GROUP)+8*(Q//q)*b*(base[2]+2*base[3])
        for m in set(compact).intersection(base):
            rhs -= compact.pop(m)*base[m]
        rhs %= GROUP
        require(compact.get(target) == 1 and known.isdisjoint(compact)
                and sorted(m.bit_length()-1 for m in compact if m != target) == specs[i]["partner_degrees"]
                and rhs == int(specs[i]["offset"],16) and gcd(rhs,GROUP) == 1
                and field_product(compact,field) == polynomial(2).pow_mod(rhs,field),
                "incorrect full-group endpoint equation")
        laws[i] = compact
    require(list(sorted(laws)) == list(range(len(PRIVATE_DEGREES))), "missing endpoint equation")
    fixed_degrees = {p.bit_length()-1 for p in known}
    for i,d in enumerate(PRIVATE_DEGREES):
        own = [w for p,w in laws[i].items() if (p.bit_length()-1) % d == 0]
        require(d > 40 and d % 5 and all(k % d for k in fixed_degrees) and own == [1]
                and any(p.bit_length()-1 == d for p in laws[i])
                and all((p.bit_length()-1) % d for j in range(i) for p in laws[j]),
                "the triangular private-degree condition failed")
    residual = laws[5].copy()
    require(residual.pop(0x19f53) == residual.pop(0x11d) == 1
            and sorted((m.bit_length()-1,w) for m,w in residual.items()) ==
            [(96,1),(140,1),(288,1),(832,1),(13984,1)], "incorrect common octic cancellation")
    reduced = {0x1d7:1,0x18361:-Q} | {m:Q for m in residual}
    offset = Q*(int(specs[5]["offset"],16)-8*(base[2]+2*base[3])) % GROUP
    require(offset == int(data["product_octic_offset"],16) and gcd(offset,GROUP) == 1
            and field_product(reduced,field) == polynomial(2).pow_mod(offset,field),
            "incorrect reduced Product octic equation")
    other = laws[3].copy()
    require(other.pop(0x18361) == 1 and len(other) == 8 and residual.keys().isdisjoint(other)
            and all(w == 1 and m.bit_length()-1 >= 28 for m,w in other.items()), "incorrect S partners")
    thirteen = {0x1d7:1} | {m:Q for m in residual.keys() | other.keys()}
    final = (offset+Q*int(specs[3]["offset"],16)) % GROUP
    require(final == int(data["product_octic_thirteen_offset"],16) and gcd(final,GROUP) == 1
            and field_product(thirteen,field) == polynomial(2).pow_mod(final,field),
            "incorrect thirteen-place Product octic equation")
    if export:
        rows = [{"target":s["target"],"rhs":s["offset"],
                 "factors":{hex(p):w for p,w in sorted(laws[i].items())}}
                for i,s in enumerate(specs)]
        rows.append({"target":"0x1d7","rhs":hex(offset),
                     "factors":{hex(p):w for p,w in sorted(reduced.items())}})
        rows.append({"target":"0x1d7","rhs":hex(final),
                     "factors":{hex(p):w for p,w in sorted(thirteen.items())}})
        export.write_text(json.dumps(rows,indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend",type=Path)
    parser.add_argument("secants",type=Path)
    parser.add_argument("--export",type=Path)
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)  # Native output contains a degree-14760 binary polynomial mask.
    data = json.loads(RECEIPT.read_text())
    known,seeds = calibrated(args.secants)
    field = polynomial(read_table()[0])
    base = full_logarithms()
    odd_calibrations(data,seeds,field,base[2]+2*base[3])
    graph_variations(data,known)
    dickson_equations(data,args.backend,known,base,field,args.export)
    print("Verified two primitive calibrations, six full-group equations and seven independent variations.")
