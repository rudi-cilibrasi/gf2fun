"""Replay rational representations of the degree-1229 elliptic sparse root.

The optional --dyadic backend is scripts/degree_1229_dyadic.cpp. It generates
the split sources and primitive-group identities for all pairs of dyadic places.
"""
import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import gcd, prod
from pathlib import Path

from check_1229_dyadic import halving_relation, native_rows
from check_1229_three_prime_logarithms import check_collision
from check_1229_three_place_quotients import field_product, require
from check_factor_base import DATA, irreducible, modulus, polynomial
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES, check_known_order
from period_coordinate import coordinate, mask_of


def verify_rows(model, field, root):
    g = polynomial(2)
    record = model["three_prime_logarithm"]
    primes = PRIMES[:3]
    m = prod(primes)
    log = record["logarithm_modulo_product"]
    residues = record["component_logs"]
    require(0 <= log < m and [log % p for p in primes] == residues, "incorrect projected logarithm")
    check_collision(record["search_witness"], residues[-1], primes[-1])
    projected_generator = g.pow_mod(GROUP // m, field)
    require(projected_generator.pow_mod(log, field) == root.pow_mod(GROUP // m, field)
            and all(projected_generator.pow_mod(m // p, field) != 1 for p in primes),
            "elliptic logarithm fails in the generator field")
    dyadic = []
    units = []
    logs = {int(p,16):int(v) for p,v in model["factor_logs"].items()}
    require(all(0 <= v < COFACTOR and polynomial(p).pow_mod(KNOWN, field) ==
                g.pow_mod(KNOWN*v, field) for p,v in logs.items()), "wrong known logarithm")
    places = set()
    used = set()
    flat = []
    secants = []
    powers = []
    for d in model["rows"]:
        j, s, lines = d["j"], d["gshift"], d["lines"]
        p, f = (int(d[n], 16) for n in ("p","q"))
        size = p.bit_length()-1
        sizes = (size, f.bit_length()-1)
        small = "small_num" in d
        if small:
            expected = (580,600) if j == 655 else (600,600)
            powers.append(j)
        else:
            expected = (640,640)
            (secants if s else flat).append(j)

        require(0 <= j < 1229 and s in (0, 1) and len(lines) == 2 and
                all(idx > 0 for idx in lines), "invalid field shift or dyadic line")
        require(p != f and not places.intersection((p,f)) and
                sizes == expected and
                irreducible(polynomial(p)) and irreducible(polynomial(f)), "invalid dyadic place")
        places.update((p,f))
        z = polynomial(p) * polynomial(f).xgcd(field)[1] % field
        frobenius = 1 << j
        forms = Counter()
        for path, sign in (("small_num",1),("small_den",-1)):
            v = polynomial(int(d.get(path,"0x1"),16))
            for fl, k in v.factor()[1]:
                forms[mask_of(fl)] += sign*k
        used.update(forms)
        h = field_product(forms, field)
        ell = sum(k*logs[fid] for fid,k in forms.items()) % COFACTOR
        full_h = int(model["full_multiplier_logs"][str(j)]) if small else 0
        require(0 <= full_h < GROUP and full_h % COFACTOR == ell and
                g.pow_mod(full_h, field) == h, "incorrect full logarithm of the scalar multiplier")
        require(h*z % field == (g if s else polynomial(1)) * root.pow_mod(frobenius, field) % field,
                "norm quotient does not give the stated conjugate")
        multiplier_log = record["multiplier_logs"][str(j)] if small else 0
        require(multiplier_log == full_h % m and
                h.pow_mod(GROUP // m, field) == projected_generator.pow_mod(multiplier_log, field),
                "incorrect numerical logarithm of the multiplier")
        quotient_log = (s + pow(2, j, m) * log - multiplier_log) % m
        require(z.pow_mod(GROUP // m, field) == projected_generator.pow_mod(quotient_log, field),
                "projected logarithm of the two-place quotient fails")
        if d.get("small_num"):
            require(s == 0 and gcd(ell, COFACTOR) == 1 and
                    all(h.pow_mod(GROUP//prime, field) != 1 for prime in PRIMES),
                    "small-factor multiplier does not satisfy an order test")
        # z = D times the conjugate of r. Store D's exponent on every local test.
        d_value = (g if s else polynomial(1)) * h.xgcd(field)[1] % field
        dyadic.append((p, f, lines, z))
        units.append((j, (s-full_h) % GROUP, d_value, z))
    require(set(logs) == used and len(places) == 138 and len(units) == 69,
            "unexpected number of distinct parents or equations")
    secant_count = sum(j == k for j in flat for k in secants)
    require((len(flat), len(set(flat)), len(secants), len(set(secants)), secant_count) ==
            (28, 21, 37, 24, 24) and sorted(powers) == [128, 139, 423, 655],
            "wrong distribution of input shifts or dyadic supports")
    unit_tests(field, units)
    print(f"The elliptic root has logarithm {log} modulo {m}. All 69 quotient projections agree.")
    return dyadic


def unit_tests(field, rows):
    # Each side now has the form d_j times the same sparse root.
    values = {}
    row_logs = []
    for j, log, multiplier, data in rows:
        d = (1229-j) % 1229
        frobenius = 1 << d
        norm_log = log * frobenius % GROUP
        norm_factor = multiplier.pow_mod(frobenius, field)
        marker = mask_of(norm_factor)
        if marker not in values:
            require(polynomial(2).pow_mod(norm_log, field) == norm_factor,
                    "full normalized scalar logarithm failed")
            fingerprints = tuple(mask_of(norm_factor.pow_mod(GROUP//p, field)) for p in PRIMES)
            values[marker] = norm_log, fingerprints
        else:
            require(values[marker][0] == norm_log, "mismatched cached local logarithm")
        local_ok = all(data.pow_mod(GROUP//p, field) != 1 for p in PRIMES)
        row_logs.append((marker, local_ok))

    factors = Counter(label for label,_ in row_logs)
    exact_pairs = 0
    for a,b in combinations(factors,2):
        ka, da = values[a]
        kb, db = values[b]
        require(gcd(ka-kb,COFACTOR) == 1, "a normalized difference is not a cofactor unit")
        primitive = all(p != q for p,q in zip(da,db,strict=True))
        require(primitive == (gcd(ka-kb, GROUP) == 1), "full scalar index disagrees with field tests")
        if primitive:
            exact_pairs += factors[a]*factors[b]
    local = {mask for mask, ok in row_logs if mask != 1 and ok}
    require(all(ok for _, ok in row_logs), "a norm quotient fails a fixed prime-index test")
    require(len(factors) == 29 and len(local) == 28 and factors[1] == 28 and
            sorted(factors.values()) == [1]*20 + [2]*4 + [3]*3 + [4,28] and
            exact_pairs == 1949, "incorrect distribution of scalar factors")
    eligible = sorted((factors[x] for x in local), reverse=True)
    require(sum(eligible) == 41 and
            sum(eligible[:13]) == 26 and sum(eligible[:12]) == 25,
            "incorrect count of local tests on the sparse root")
    print("69 scalar identities, 138 distinct irreducibles, 28 primitive scalar factors"
          " over the secant family and 1,949 full-order scalar differences.")
    print("Primitive quotients among all 69: either 16 to 41 or 43 to 69,"
          " according to the order of the sparse root.")


def verify_native(backend, field, row):
    p, f, lines, secant = row
    rows = native_rows(backend,"expand-lines",mask_of(field),zip((p,f),lines,strict=True))
    sides = {p:[],f:[]}
    for m,c,a,b in rows:
        sides[m].append((c,a,b))
    weights = Counter()
    for m,sign in ((p,1),(f,-1)):
        half = (m.bit_length()-1)//2
        edge = sides[m]
        require(len(edge) == 1029 and all(c.bit_length()-1 == half for c,_,_ in edge) and
                sum(a for _,a,_ in edge) == 1025 and sum(b for _,_,b in edge) == 4,
                "incorrect dyadic census")
        halving_relation(m,edge,field)
        for c,a,b in edge:
            weights[c] += sign*(a-1024*b)
    require(Counter(e for e in weights.values() if e)=={1:1025,-1:1025,1024:4,-1024:4}, "unexpected signed multiplicity distribution")
    correction = ((p.bit_length()-f.bit_length())//2)*1024
    weights[0xa] += correction
    require(field_product(weights,field) == secant.pow_mod(1024,field), "failed first dyadic round")
    return (p.bit_length()-1)//2, (f.bit_length()-1)//2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic",type=Path)
    parser.add_argument("--workers",default=4,type=int)
    parser.add_argument("--derive-full-multipliers", action="store_true",
                        help="reconstruct the full multiplier exponents from the binary factor base")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    rows = json.loads((DATA/"degree-1229-elliptic-short-quotients.json").read_text())
    f0 = int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"],16)
    f = polynomial(f0)
    models = json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
    model, = (r for r in models if r["q"] == 1024)
    z = polynomial(int(rows["root"],16))
    taps = rows["taps"]
    sparse = modulus(1229,taps)
    require(taps == [136,683,819] and z.degree() < 1229 and irreducible(sparse) and
            sparse.compose_mod(z,f) == 0 and
            coordinate(sparse).compose_mod(z,f) == polynomial(int(model["period_hex"],16)),
            "invalid rationally split elliptic root")
    check_known_order(sparse)
    if args.derive_full_multipliers:
        from check_1229_complete_factor_base_logs import full_logarithms
        from check_1229_partial_circles import derive
        table = full_logarithms()
        _, extra = derive(table, GROUP)
        table.update(extra)
        for row in rows["rows"]:
            if "small_num" not in row:
                continue
            exponent = 0
            for key, sign in (("small_num", 1), ("small_den", -1)):
                for factor, count in polynomial(int(row[key], 16)).factor()[1]:
                    exponent += sign * count * table[mask_of(factor)]
            require(exponent % GROUP == int(rows["full_multiplier_logs"][str(row["j"])]),
                    "full scalar logarithm disagrees with factor-base reconstruction")
    dyadic = verify_rows(rows, f,z)
    if args.dyadic:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            counts = Counter(pool.map(lambda row:verify_native(args.dyadic,f,row),dyadic))
        require(counts == {(300,300):3,(290,300):1,(320,320):65}, "unexpected degree-halving count")
        print("Secant split for each of 69: 2,058 places, binary degrees",counts)

if __name__ == "__main__":
    main()
