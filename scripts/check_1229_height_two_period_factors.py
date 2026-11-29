"""Verify six exact height-two eliminations in the Gauss period and two rational-cubic models."""
import argparse
import gzip
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, Q, binary_polynomial, bits, quadratic_constants, scalar
from check_1229_height_two_translated_circles import model as scalar_labels
from check_1229_height_two_sparse_pencils import pencil_through
from period_coordinate import mask_of
from check_1229_three_prime_logarithms import require
from check_factor_base import DATA, polynomial
from check_degree_1229 import COFACTOR, GROUP, KNOWN

RECEIPT = DATA / "degree-1229-height-two-period-factors.json"
PRIME = 36871


def check_rows(rows, profiles=False, cofactor=None, export=None, census=None, jobs=2):
    archive = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    field, = [r for r in archive["models"] if (r["u"],r["v"]) == (6,246)]
    small = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)),var="z")
    ring = fq_default_poly_ctx(small)
    scalars = [scalar(i,small) for i in range(Q)]
    larger, large = quadratic_constants()
    theta = scalar(archive["constant_generator_in_quadratic_extension"],larger)
    embed = [binary_polynomial(i,large)(theta) for i in range(Q)]
    restrict = {bits(z):i for i,z in enumerate(embed)}
    require(len(restrict) == Q, "incorrect constant inclusion")
    packed = int(field["relative_modulus_packed_hex"],16)
    f = ring([scalars[(packed>>(10*i)) & 1023] for i in range(1230)])
    t = ring.gen()
    y = t.pow_mod(Q,f)
    u,v = scalars[6],scalars[246]
    require((t*(y*y+y+v)+u)%f == 0, "incorrect height-two field equation")
    generator = binary_polynomial(int(field["certified_generator_hex"],16),ring)%f
    targets = {"period":binary_polynomial(int(field["period_hex"],16),ring)%f}
    curves = json.loads((DATA/"degree-1229-period-cubic-logarithms.json").read_text())
    for i,case in enumerate(curves["cubic_models"]):
        s = binary_polynomial(int(case["root_hex"],16),ring).compose_mod(generator,f)
        b,tv = s.pow_mod(case["u"],f),s.pow_mod(case["v"],f)
        den = (tv*tv+tv+1)%f
        w = (b+tv)*den.xgcd(f)[1]%f
        require((w*w*(w+1))%f == b and (w*w+w+1)%f == tv*w%f,
                "rational parametrization fails in the target field")
        targets.update({f"s{i}":s,f"w{i}":w,f"l{i}":w+1,f"q{i}":(w*w+w+1)%f})

    if census is not None:
        absolute = polynomial(int(field["binary_modulus_hex"],16))
        constant = polynomial(int(field["constant_generator_hex"],16))
        # Each coefficient has ten bits in the constant power basis.
        embeddings = [0]
        power = polynomial(1)
        for _ in range(10):
            mask = mask_of(power)
            embeddings.extend([value ^ mask for value in embeddings])
            power = power*constant%absolute
        require(power == (constant**3+1)%absolute, "incorrect binary constant embedding")
        def scan(item):
            name,value = item
            binary_value = 0
            for i,coefficient in enumerate(value):
                binary_value ^= embeddings[bits(coefficient)]<<i
            inputs = f"{int(field['relative_modulus_packed_hex'],16)} {binary_value}"
            run = subprocess.run([census.resolve(),"census"],input=inputs,text=True,
                                 capture_output=True,check=True)
            found = set()
            counts = {3:0,4:0}
            for line in run.stdout.splitlines():
                j,*coefficients = map(int,line.split())
                place = ring([scalars[c] for c in coefficients])
                counts[place.degree()] += 1
                if pencil_through(place,u,v,small,ring):
                    found.add((name,j,tuple(coefficients)))
            return found,counts
        positives = set()
        sizes = {3:0,4:0}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for found,counts in pool.map(scan,targets.items()):
                positives.update(found)
                for d in sizes:
                    sizes[d] += counts[d]
        require(sizes == {3:3782,4:2773} and
                positives == {(r["source"],r["j"],tuple(r["p"])) for r in rows},
                "incorrect cubic/quartic census")
        print("Verified all 3,782 cubic and 2,773 quartic incidences in the nine sources.")

    index = scalar_labels()[1]
    logs = np.frombuffer(gzip.decompress((DATA/"degree-1229-height-two-radon-36871.bin.gz").read_bytes()),
                         dtype="<u2")
    def label(a):
        j = index[Q*restrict[bits(a+a**Q)]+restrict[bits(a**(Q+1))]]
        require(j >= 0,"invalid linear norm label")
        return j
    unit = larger.gen()**(Q-1)
    require(unit**(Q+1) == 1 and all(unit**((Q+1)//p) != 1 for p in (5,41)), "invalid norm-circle group")
    X = large.gen()
    h = X*X+X+embed[246]
    hroots = h.roots()
    hlabels = [label(a) for a,j in hroots for _ in range(j)]
    modulus = COFACTOR if cofactor is not None else PRIME
    if cofactor is not None:
        with np.load(cofactor) as checkpoint:
            digits = checkpoint["value"]
            require(str(checkpoint["kind"]) == "checked" and int(checkpoint["j"]) == len(logs)
                    and digits.dtype.kind == "u" and digits.shape == (len(logs)+1,43)
                    and int(digits.max()) < (1<<22) and not digits[-1].any(),
                    "invalid cofactor solution checkpoint")
        def get_log(i):
            value = sum(int(v) << (22*k) for k,v in enumerate(digits[i]))
            require(value < COFACTOR,"noncanonical projected logarithm")
            return value
    else:
        def get_log(i):
            return int(logs[i])
    require(get_log(0) == 1,"height-two solution has the wrong anchor")
    receipt = json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())
    old = {r["name"]: r for r in receipt["elements"]}
    binary = next(row for row in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if row["q"]==1024)
    ambient = polynomial(int(binary["modulus_hex"],16))
    original_anchor = polynomial(int(old["W0"]["power_basis_hex"],16))
    projected_anchor = original_anchor.pow_mod(GROUP//modulus,ambient)
    checked = {}
    values = {}
    exponents = {}
    def verify_value(name, h, exponent):
        require(projected_anchor.pow_mod(exponent,ambient) == h.pow_mod(GROUP//modulus,ambient),
                f"original-field exponent failed at {name}")
        checked[name] = {"exponent":str(exponent),"gcd_with_modulus":str(gcd(exponent,modulus))}
        values[name],exponents[name] = h,exponent
    output = []
    for r in rows:
        name,j = r["source"],r["j"]
        target = targets[name].pow_mod(1<<j,f)
        p = ring([scalars[n] for n in r["p"]])
        require(p.is_monic() and p.is_irreducible() and (target%p).is_zero(), "missing irreducible factor")
        P = large([embed[n] for n in r["p"]])
        a = embed[r["a"]]
        b,c = scalar(r["b"],larger)/a,embed[r["c"]]/a
        radius = (b**(Q+1)+c)**(Q//2)
        require(radius != 0,"singular source")
        S = X**(Q+1)+b*X+b**Q*X**Q+c
        radius_point,source,source_labels = radius,large.one(),[]
        for _ in range(Q+1):
            point = b**Q+radius_point
            source *= X+point
            source_labels.append(label(point))
            radius_point *= unit
        require(source == S,"incorrect source root product")
        D = (X+b)*embed[6]+(b**Q*X+c)*h
        conjugate = lambda poly: large([coefficient**Q for coefficient in poly])
        multiplicity = 2 if P.degree() == 3 else 1
        compact = D*conjugate(D)
        quotient,rem = divmod(compact,P**multiplicity)
        require(rem.is_zero() and quotient.degree()==6-P.degree()*multiplicity,"incomplete elimination")
        roots = quotient.roots()
        require(sum(j for _,j in roots) == quotient.degree(), "unsplit residual")
        ulabels = [label(point) for point,j in roots for _ in range(j)]
        def descend(poly):
            return ring([scalars[restrict[bits(a)]] for a in poly])
        lhs = descend(S*conjugate(S))*(y*y+y+v)**2%f
        rhs = descend(compact).compose_mod(y,f)
        require(lhs == rhs and not lhs.is_zero(), "signed identity failed in the original field")
        def exponent_at(table, m):
            numerator = (2*sum(table(i) for i in source_labels)+2*Q*sum(table(i) for i in hlabels)
                         -Q*sum(table(i) for i in ulabels))
            return numerator*pow(2*Q*multiplicity,-1,m)%m
        e = exponent_at(lambda i: int(logs[i]),PRIME)
        relative = exponent_at(get_log,modulus)
        key = f"{name}-{j}"
        verify_value(key,polynomial(int(old[key]["power_basis_hex"],16)),relative)
        small_part = ring.one()
        linear_terms = []
        for coefficients,power in r["small_factors"]:
            factor = ring([scalars[a] for a in coefficients])
            require(factor.degree() in (1,2) and factor.is_monic() and factor.is_irreducible() and power>0,
                    "incorrect small divisor")
            small_part *= factor**power
            over_k = large([embed[a] for a in coefficients])
            expanded = [label(z) for z,count in over_k.roots() for _ in range(count)]
            require(len(expanded)==factor.degree(),"small divisor did not split")
            linear_terms.extend(expanded*power)
        block = p*small_part
        rest,rem = divmod(target,block)
        census = t.pow_mod(Q*Q,rest)+t
        require(rem.is_zero() and census.gcd(rest).is_one() and
                [bits(c) for c in block] == r["solved_block"], "incomplete small-factor block")
        block_log = (relative+sum(get_log(i) for i in linear_terms)*pow(2,-1,modulus))%modulus
        verify_value(key+"-block",polynomial(int(r["solved_block_power_basis_hex"],16)),block_log)
        profile = (sorted(factor.degree() for factor,power in target.factor()[1] for _ in range(power))
                   if profiles else r.get("factor_degrees",[]))
        output.append((name,j,e,profile))
    left,right = "w0-840","l0-840"
    for suffix in ("","-block"):
        key1,key2 = left+suffix,right+suffix
        h = values[key1]**2*values[key2]%ambient
        e = (2*exponents[key1]+exponents[key2])%modulus
        verify_value("joint"+(suffix or "-cubics"),h,e)
    if export is not None:
        result = {"modulus":str(modulus),"anchor":"height-two (6,246) W0","elements":checked}
        tmp = export.with_suffix(".tmp")
        tmp.write_text(json.dumps(result,indent=2)+"\n")
        tmp.replace(export)
    return output


def main(profiles=False, cofactor=None, export=None, census=None, jobs=2):
    rows = json.loads(RECEIPT.read_text())
    observed = check_rows(rows,profiles,cofactor,export,census,jobs)
    require(len(rows)==6 and all((r["log_to_anchor_mod_36871"],r["factor_degrees"]) ==
                                 (e,profile) for r,(_,_,e,profile) in zip(rows,observed,strict=True)),
            "incorrect projected exponent or factorization profile")
    for name,j,e,profile in observed:
        print(f"{name}, j={j}, normalized log {e}, largest complement degree {max(profile)}.")
    print("Verified all six compact identities, each factor's sparse incidence, and all six normalized exponents.")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--profiles",action="store_true",help="refactor each complete source representative")
    args.add_argument("--cofactor",type=Path,metavar="CHECKPOINT",help="verify the completed 943-bit solution")
    args.add_argument("--export",type=Path,help="write the 14 checked exponents, including the two combined values")
    args.add_argument("--census",type=Path,metavar="BACKEND",
                      help="recompute all incidences with check_1229_height_two_sparse_pencils.cpp")
    args.add_argument("--jobs",type=int,default=2)
    options = args.parse_args()
    main(options.profiles,options.cofactor,options.export,options.census,options.jobs)
