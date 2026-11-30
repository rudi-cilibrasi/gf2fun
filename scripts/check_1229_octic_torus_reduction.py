"""Recover the 30 binary octic logarithms from a structured degree-40 table.

Run with CPython 3.11, python-flint 0.9.0 and SymPy. Optional --sector and
--dyadic take the two native executables documented by the Product-sector
verifier and regenerate the original signed occurrences.
"""

import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import gzip
import json

from sympy import Matrix

from check_1229_complete_factor_base_logs import full_logarithms, native_powers
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import H0, H1, K, Q, T, binary_factors, coefficient_norm, element
from check_1229_product_quadratic_sector import ARCHIVE as SECTOR, sector
from check_1229_sieved_quotients import require
from check_1229_three_place_quotients import field_product
from period_coordinate import mask_of
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial


ARCHIVE = DATA / "degree-1229-octic-torus-reduction.json"


def quotient(matrix, n, d):
    a, b, c, e = matrix
    u, v = a*n + b*d, c*n + e*d
    return u*v, (u+v)**2


def hermitian(h, l, n, m, z):
    a, b, u = h
    return (a*l + u**Q*n)*m + (u*l + b*n)*z


def pencil(masks, field, base):
    matrix = [element(v) for v in masks[:4]]
    h = [element(v) for v in masks[4:]]
    a, b, c, e = matrix
    require(a*e != b*c and h[0]**Q == h[0] and h[1]**Q == h[1]
            and h[0]*h[1] != h[2]**(Q+1), "invalid projectivity or Hermitian form")
    degree = next(j for j in (1, 2, 4) if all(x.frobenius(j) == x for x in matrix+h))
    den, num = quotient(matrix, T, K.one())
    source = hermitian(h, den, num, den**Q, num**Q)
    left = quotient(matrix, H0, H1)
    right = quotient([x**Q for x in matrix], T, K.one())
    compact = hermitian(h, *left, *right)
    s = coefficient_norm(source, degree)
    j = coefficient_norm(compact, degree)
    h1 = polynomial(10)
    require(j.pow_mod(Q, field) == (s % field)*h1.pow_mod(2*degree*Q, field) % field,
            "incorrect source-to-compact identity")

    source_factors = binary_factors(s)
    require(all(40 % (m.bit_length()-1) == 0 for m in source_factors), "source outside the quartic extension")
    compact_factors = binary_factors(j)
    require(all(20 % (m.bit_length()-1) == 0 or m.bit_length() == 9 for m in compact_factors),
            "non-octic outside the base on a compact side")
    residual = Counter({m: Q*n for m, n in compact_factors.items()})
    residual.subtract(source_factors)
    offset = 2*degree*Q*(base[2]+2*base[3])
    for m in set(base).intersection(residual):
        offset -= residual.pop(m)*base[m]
    require(all(m.bit_length()-1 in (8, 40) for m in residual if residual[m]), "uncalibrated compact factor")
    return ({m: e for m, e in residual.items() if e}, offset % GROUP)


def encode(masks):
    return sha256("".join(f"{m:x}\n" for m in sorted(masks)).encode()).hexdigest()


def linear_combination(pencils, coefficients):
    exp = 0
    terms = Counter()
    for (row, rhs), value in zip(pencils, coefficients, strict=True):
        value = int(value)
        if value:
            exp += value*rhs
            terms.update({m: e*value for m, e in row.items()})
    return {m: e % GROUP for m, e in terms.items() if e % GROUP}, exp % GROUP


def rmod(x):
    n, d = x.as_numer_denom()
    return int(n)*pow(int(d), -1, GROUP) % GROUP


def sector_update(ledger, old, weights):
    """Correct the raw signed coefficients for eliminations in the preceding section."""
    known = {m for m, _, _ in old["terms"]}
    ans = {m: (0 if m in known else w) for m, w in ledger.items()}
    for _, _, _, row, _, n, d, _ in old["rows"]:
        k = n*pow(d, -1, GROUP) % GROUP
        for m, e, w in row:
            if m in ans and m not in known:
                require(w == ledger[m], "old Product ledger disagreement")
                ans[m] = (ans[m]-e*k) % GROUP
    return sum(int(bool((w+weights[m]) % GROUP))-int(bool(w % GROUP)) for m,w in ans.items())


def check(data, full_sector=None, powers=None, export=None, terminal_logs=None):
    base = full_logarithms()
    field_mask, _ = read_table()
    field = polynomial(field_mask)
    pencils = [pencil(row, field, base) for row in data["pencils"]]
    targets = [t for t in range(257, 512, 2) if irreducible(polynomial(t))]
    a = Matrix([[row.get(t, 0) for t in targets] for row, _ in pencils[:30]])
    require(len(targets) == 30 and gcd(int(a.det()), GROUP) == 1, "octic pivot determinant")
    high = {m for row, _ in pencils[:30] for m in row if m.bit_length() == 41}
    inv = a.inv().applyfunc(rmod)
    recipes = [linear_combination(pencils[:30], list(inv.row(i))) for i in range(30)]
    for t, (law, _) in zip(targets, recipes, strict=True):
        require({m: e for m, e in law.items() if m.bit_length() == 9} == {t: 1}, "uneliminated octic")
    indices = [gcd(rhs, GROUP) for _, rhs in recipes]
    summary = {"terminal_count": len(high), "terminal_sha256": encode(high),
               "determinant": str(a.det()), "unit_offsets": indices.count(1),
               "max_pencils": max(sum(x != 0 for x in inv.row(i)) for i in range(30))}
    # One membership in the older quadratic catalogue can be calibrated by a
    # direct field power, independent of the way its exponent was recovered.
    settled = {int(m, 16): int(v, 16) for m, v in data["settled"].items()}
    g = polynomial(2)
    require(settled.keys() <= high and all(g.pow_mod(e, field) == polynomial(m)
            for m,e in settled.items()), "incorrect terminal calibration")
    shortened = []
    numerical = []
    for t, (law, rhs) in zip(targets, recipes, strict=True):
        coefficients = dict(law)
        for m, e in settled.items():
            rhs = (rhs-coefficients.pop(m,0)*e) % GROUP
        coordinate = field_product(coefficients,field)
        require(coordinate == g.pow_mod(rhs,field), "effective full-group equality for an octic")
        numerical.append((mask_of(coordinate),rhs))
        shortened.append((coefficients,rhs))
    summary["remaining"] = len(high-set(settled))
    summary["remaining_unit_offsets"] = sum(gcd(rhs,GROUP)==1 for _,rhs in shortened)
    if powers:
        native_powers(powers,field_mask,numerical,1)
    if export:
        # Each line gives target, right hand side, then degree-40 mask/coefficient pairs.
        with export.open("w") as stream:
            for t,(co,rhs) in zip(targets,shortened,strict=True):
                pairs = " ".join(f"{m} {e}" for m,e in sorted(co.items()) if m!=t)
                print(t,rhs,pairs,file=stream)
    if terminal_logs:
        logs = {}
        for line in terminal_logs.read_text().splitlines():
            mask, e = (int(s,0) for s in line.split())
            require(mask not in logs and 0 <= e < GROUP, "invalid or repeated terminal exponent")
            logs[mask]=e
        for t,(co,rhs) in zip(targets,shortened,strict=True):
            terms = co.keys()-{t}
            if terms <= logs.keys():
                v = (rhs-sum(co[m]*logs[m] for m in terms)) % GROUP
                require(g.pow_mod(v,field)==polynomial(t),"supplied terminal logs give an incorrect octic")
                print(f"{t:#x} {v}")
    w = g*g+g
    kappa_log = (2*(base[2]+2*base[3])-(base[2]+base[3])-base[7]) % GROUP
    require(gcd(kappa_log,GROUP) == gcd(base[2]+base[3],GROUP) == gcd(base[7],GROUP) == 1,
            "primitive Zech multipliers")
    require(polynomial(0x17b)*(w+1) == w**5+1
            and polynomial(0x1cf).pow_mod(Q,field) ==
            g.pow_mod(Q*kappa_log,field)*(w.pow_mod(Q+1,field)+1) % field,
            "Zech expressions for the two elliptic octics")
    by_name = {}
    for name, ident in data["examples"].items():
        coeffs = [0]*len(pencils)
        for ix, num, den in ident["combine"]:
            coeffs[ix] = num*pow(den, -1, GROUP) % GROUP
        law, rhs = linear_combination(pencils, coeffs)
        octics = {hex(m): e if e < GROUP//2 else e-GROUP for m,e in law.items() if m.bit_length()==9}
        require(octics == ident["octics"], "incorrect distinguished low factors")
        high_exponents = {m:e if e < GROUP//2 else e-GROUP for m,e in law.items() if m.bit_length()==41}
        require(all(abs(e) <= 1024 for e in high_exponents.values()), "unexpected large exponent")
        values = {int(m,16):e for m,e in octics.items()} | high_exponents
        require(field_product(values,field) == g.pow_mod(rhs,field), "wrong full numerical logarithm")
        by_name[name] = (high_exponents,rhs)
        summary[name] = {"terms":len(high_exponents),"sha256":encode(high_exponents),
                         "weights":sorted(Counter(high_exponents.values()).items()),
                         "full_log":hex(rhs),"order_index":gcd(rhs,GROUP)}

    with gzip.open(SECTOR, "rt") as stream:
        old=json.load(stream)
    high_exponents,rhs=by_name["product"]
    raw={m:0 for m in high_exponents}
    for m,weight in data["raw_product_hits"]:
        require(m in raw and weight, "invalid signed sector occurrence")
        raw[m]=weight
    change=sector_update(raw,old,{m:5*e for m,e in high_exponents.items()})
    summary["product_sector"]={"raw_hits":sum(bool(w) for w in raw.values()),
                               "remaining_degree40":1068169224+change,
                               "updated_offset":hex((int(old["exponent"])-5*rhs)%GROUP),
                               "updated_index":gcd(int(old["exponent"])-5*rhs,GROUP)}
    if full_sector:
        dyadic,backend,jobs,temp = full_sector
        sector(old,field_mask,dyadic,backend,jobs,raw|{0x12b:-5,0x1d7:-5},temp)
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--powers",type=Path,help="compiled census_1229_factor_base.cpp")
    parser.add_argument("--export",type=Path,help="write the 30 solved octic rows in decimal")
    parser.add_argument("--terminal-logs",type=Path,help="mask exponent pairs, decimal or 0x-prefixed, for any available terminals")
    parser.add_argument("--sector",type=Path)
    parser.add_argument("--dyadic",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--temp-directory",type=Path)
    args=parser.parse_args()
    if bool(args.sector)!=bool(args.dyadic) or args.jobs<1:parser.error("provide both executables and a positive job count")
    data=json.loads(ARCHIVE.read_text())
    full=(args.dyadic.resolve(),args.sector.resolve(),args.jobs,args.temp_directory) if args.sector else None
    summary=check(data,full,args.powers,args.export,args.terminal_logs)
    require(json.dumps(summary,sort_keys=True)==json.dumps(data["summary"],sort_keys=True),"receipt mismatch")
    print(f"Verified the octic matrix and {summary['terminal_count']:,} degree-40 places; "
          f"the updated Product sector has {summary['product_sector']['remaining_degree40']:,} degree-40 places.")


if __name__ == "__main__":
    main()
