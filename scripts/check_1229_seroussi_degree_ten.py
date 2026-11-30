"""Check the exact two-round descent of the degree-ten denominator at shift 540.

Use CPython 3.11, NumPy, SymPy and python-flint 0.9.0. Build the native norm checker
from check_1229_height_two_norm_bank.cpp with C++17, -O3 and -lntl -lgmp. The
--backend argument names it. The default cofactor table is the published
height-two archive. The complete replay uses one CPU.
"""
import argparse
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import subprocess

import numpy as np

from check_1229_hermitian_descent import F, K, Q, T, bits, element, matrix, pencil, product
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_large_places import fraction, packed, read_model, unpack
from check_1229_seroussi_septic import pencil as real_pencil
from check_1229_seroussi_sextic_descent import quadratic
from check_1229_seroussi_sextic_quartics import circle, scalar_indices
from check_1229_translated_circles import Constants
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


ARCHIVE = DATA / "degree-1229-seroussi-degree-ten.json.gz"
BASE_LOGS = DATA / "degree-1229-height-two-cofactor.h2log"
FIELD_SIZE = Q**2


def kpack(p):
    return sum(bits(c) << (20*i) for i, c in enumerate(p))


def kunpack(mask):
    return K([element((mask >> (20*i)) % FIELD_SIZE) for i in range((mask.bit_length()+19)//20)])


def hermitian_terms(h, parent, u, denominator, compact_degrees=None):
    """Verify a complete split source and return its signed irreducible factors."""
    m = len(h)-1
    require(all(h[i][j] == h[j][i].frobenius(10) for i in range(m+1) for j in range(m+1)),
            "matrix is not Hermitian")
    source = sum((c*T**(i+Q*j) for i, row in enumerate(h) for j, c in enumerate(row)), K.zero())
    members = pencil(h)
    require(len(members) == Q+1 and product(members[:]).monic() == source.monic(),
            "Hermitian members do not multiply to the source")
    compact = sum((u**i*denominator**(m-i)*K(row) for i, row in enumerate(h)), K.zero())
    residual, rem = divmod(compact, parent)
    require(rem.is_zero() and not residual.is_zero(), "prescribed place missing from compact")
    if compact_degrees is not None:
        degrees = sorted(p.degree() for p, e in residual.factor()[1] for _ in range(e))
        require(degrees == compact_degrees, "incorrect compact quotient factor degrees")
    terms = Counter()
    for side, polynomials in ((1, members), (-Q, (residual,))):
        for v in polynomials:
            for p, e in v.factor()[1]:
                terms[kpack(p)] += side*e
    return {v: e for v, e in terms.items() if e}


def norm_terms(terms, field, restrict):
    """Take k/B coefficient norms, preserving signed multiplicities and real roots."""
    bar, mul = field.bar, field.multiply
    result = Counter()
    for mask, e in terms.items():
        degree = (mask.bit_length()-1)//20
        n = mask % FIELD_SIZE
        if degree == 1:
            if n == bar[n]:
                result[Q+int(restrict[n])] += 2*e
                continue
            coefficients = [mul(n, bar[n]), n ^ bar[n], 1]
        else:
            require(degree == 2, "higher terminal k-degree")
            s = (mask >> 20) % FIELD_SIZE
            coefficients = [mul(n, bar[n]), mul(s, bar[n]) ^ mul(bar[s], n),
                            n ^ bar[n] ^ mul(s, bar[s]), s ^ bar[s], 1]
        small = [int(restrict[v]) for v in coefficients]
        require(min(small) >= 0, "norm coefficient lies outside B")
        result[sum(c << (10*i) for i, c in enumerate(small))] += e
    return result


def signed_product(terms, field, scalars):
    """Multiply small-degree factors in blocks and apply each common exponent once."""
    ring = field.context()
    groups = defaultdict(list)
    for mask, e in terms.items():
        groups[e].append(mask)
    result = ring.one()
    for e, masks in groups.items():
        block_product = ring.one()
        for i in range(0, len(masks), 256):
            block = [unpack(m, ring, scalars) for m in masks[i:i+256]]
            block_product = block_product*product(block) % field
        factor = block_product.pow_mod(abs(e), field)
        result = result*(factor if e > 0 else factor.inverse_mod(field)) % field
    return result


def numeric_quartics(rows, support, u, denominator, real, restrict, field, index, logs):
    verified = {}
    for label, bmask, signed, a, b, c, exponent, coordinate in rows:
        place = quadratic(int(label, 16))
        dual = K([v.frobenius(10) for v in place])
        bplace = place*dual
        mask = sum(int(restrict[bits(v)]) << (10*i) for i, v in enumerate(bplace))
        require(place.is_irreducible() and place != dual and int(bmask,16) == mask and
                mask not in verified and support[mask] == signed != 0, "incorrect quartic occurrence")
        points = circle(field, real, a, b, c)
        compact = (element(a)*T+element(b))*u + (element(b).frobenius(10)*T+element(c))*denominator
        residual, rem = divmod(compact, place)
        require(rem.is_zero() and 0 <= residual.degree() <= 1, "incorrect secondary compact")
        value = sum(logs[i] for i in index[points])-1
        if residual.degree() == 1:
            value -= Q*logs[index[bits(residual[0]/residual[1])]]
        value = value*pow(Q, -1, COFACTOR) % COFACTOR
        require(value == int(exponent) and gcd(value,COFACTOR) == 1, "incorrect quartic logarithm")
        verified[mask] = (int(coordinate,16), value)
    return verified


def native_checks(backend, model, verified):
    common, = [m for m in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if m["q"]==Q]
    bridge = json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())
    anchor, = [v for v in bridge["elements"] if v["name"]=="W0"]
    header = [int(model["binary_modulus_hex"],16), int(common["modulus_hex"],16),
              int(model["constant_generator_hex"],16), int(model["certified_generator_hex"],16),
              int(anchor["power_basis_hex"],16), COFACTOR, *PRIMES, len(verified)]
    rows = [header, *([m, coord, e] for m, (coord, e) in verified.items())]
    subprocess.run([backend.resolve()], input="\n".join(" ".join(map(str,r)) for r in rows)+"\n",
                   text=True, check=True)


def cubic_fibre_masks(field, real, restrict):
    """Norm all irreducible quadratic members of the literal cubic fibre."""
    mul = field.multiply
    t = field.elements
    f, g = (932,1,689), (1,609,205)
    c, b, a = [real[i] ^ mul(t,real[j]) for i,j in zip(f,g)]
    regular = (a != 0) & (b != 0)
    a, b, c = a[regular], b[regular], c[regular]
    inverse = field.power[(-field.log[a]) % (FIELD_SIZE-1)]
    b, c = mul(b,inverse), mul(c,inverse)
    # X^2 + b X + c is irreducible iff Tr(c/b^2) = 1.
    v = mul(c,field.power[(-2*field.log[b]) % (FIELD_SIZE-1)])
    trace = v.copy()
    for _ in range(19):
        v = field.square[v]
        trace ^= v
    require(np.all(trace<=1) and np.count_nonzero(trace)==2*262144, "incorrect quadratic fibre count")
    b, c = b[trace==1], c[trace==1]
    B, C = field.bar[b], field.bar[c]
    result = np.full(len(b),1<<40,dtype=np.int64)
    for i, coefficient in enumerate((mul(c,C), mul(b,C)^mul(B,c), c^C^mul(b,B), b^B)):
        coefficient = restrict[coefficient]
        require(np.all(coefficient>=0), "quartic fibre outside the base field")
        result |= coefficient.astype(np.int64) << (10*i)
    unique,counts = np.unique(result,return_counts=True)
    require(len(unique)==262144 and np.all(counts==2), "incorrect conjugate fibre pairs")
    return set(map(int,unique))


def septic_supplement(record, numerator, rel, scalars, u, denominator, real, restrict, field, index, logs,
                      decic_rest, decic_poly, decic_coordinate, decic_log, solved, linear_ratio):
    """Intersect the published septic equation and check both original-root multipliers."""
    previous = json.loads((DATA/"degree-1229-seroussi-septic.json").read_text())
    decode = lambda mask: unpack(int(mask,16), rel.context(), scalars)
    target = decode(previous["target"])
    require(target in {p for p,e in numerator.factor()[1] if p.degree()==7 and e==1},
            "wrong septic numerator")
    first = real_pencil(target, *(decode(v) for v in previous["septic_line"]), rel, scalars)
    quintics = {m for m in first if m.bit_length()==51}
    terms = Counter({m:Q*e for m,e in first.items() if m not in quintics})
    for m, a, b in previous["quintic_lines"]:
        mask = int(m,16)
        quintics.remove(mask)
        for v,e in real_pencil(decode(m), decode(a), decode(b), rel, scalars).items():
            terms[v] += first[mask]*e
    terms = {m:e for m,e in terms.items() if e}
    digest = sha256("".join(f"{m} {e}\n" for m,e in sorted(terms.items())).encode()).hexdigest()
    require(not quintics and digest == "dbaac01e3472d8579bef8faf6202f3f395a9ea51d8f7a4a8b1bb1c7f82fe512c",
            "incorrect archived septic relation")
    require(target.pow_mod(Q*Q,rel) == scalars[420]*signed_product(terms,rel,scalars) % rel,
            "the septic product fails in the original relative field")
    verified = numeric_quartics(record["rows"],terms,u,denominator,real,restrict,field,index,logs)
    require(len(verified)==52, "missing numerical septic quartic")
    update_terms = {m:terms[m] for m in verified}
    update_log = sum(terms[m]*v[1] for m,v in verified.items()) % COFACTOR
    require(update_log == int(record["update_exponent"]) and gcd(update_log,COFACTOR)==1,
            "incorrect septic correction exponent")
    update_poly = signed_product(update_terms,rel,scalars)
    verified[packed(update_poly)] = int(record["update_coordinate"],16), update_log
    remainder = {m for m in terms if m.bit_length()==41 and m not in update_terms}
    for m in terms:
        if m.bit_length()==31:
            f = unpack(m,rel.context(),scalars)
            if f[0] != (f[2]+scalars[1])*scalars[246]+scalars[6]:
                remainder.add(m)
    require(Counter((m.bit_length()-1)//10 for m in remainder)=={3:72711,4:54743}
            and not remainder.intersection(decic_rest), "incorrect common residual support")

    common, = [m for m in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if m["q"]==Q]
    mod = polynomial(int(common["modulus_hex"],16))
    sol = json.loads((DATA/"degree-1229-seroussi-large-places.json").read_text())
    row, = [v for v in sol["reductions"] if v["target"]=="three" and v["frobenius"]==540]
    old = polynomial(int(sol["solved_coordinate"],16)).pow_mod(1<<540,mod)
    old = old*polynomial(int(row["binary_coordinate"],16)) % mod
    old_log = (pow(2,540,COFACTOR)*int(sol["solved_log"])+int(row["cofactor_log"])) % COFACTOR
    seven = polynomial(int(previous["binary_coordinate"],16))*polynomial(int(record["update_coordinate"],16)) % mod
    seven_log = (int(previous["cofactor_log"])+update_log) % COFACTOR
    whole = old.pow_mod(Q*Q,mod)*seven*polynomial(decic_coordinate).xgcd(mod)[1] % mod
    whole_log = (old_log*Q*Q+seven_log-decic_log) % COFACTOR
    seven_terms = {m:e for m,e in terms.items() if m not in remainder}
    seven_poly = signed_product(seven_terms,rel,scalars)
    old_poly = solved.pow_mod(1<<540,rel)*linear_ratio % rel
    whole_poly = old_poly.pow_mod(Q*Q,rel)*seven_poly*decic_poly.inverse_mod(rel) % rel
    verified[packed(seven_poly)] = int(record["septic_coordinate"],16), seven_log
    verified[packed(whole_poly)] = int(record["whole_coordinate"],16), whole_log
    bridge = json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())
    w0, = [v for v in bridge["elements"] if v["name"]=="W0"]
    anchor = polynomial(int(w0["power_basis_hex"],16)).pow_mod(KNOWN,mod)
    for name, v, e in (("septic",seven,seven_log),("whole",whole,whole_log)):
        require(e == int(record[name+"_exponent"]) and v == polynomial(int(record[name+"_coordinate"],16))
                and gcd(e,COFACTOR)==1 and v.pow_mod(KNOWN,mod)==anchor.pow_mod(e,mod)
                and all(not v.pow_mod(GROUP//p,mod).is_one() for p in PRIMES),
                "nonprimitive revised multiplier")
    return verified, {m for m in terms if m.bit_length()==41}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True)
    parser.add_argument("--cofactor", type=Path, default=BASE_LOGS)
    parser.add_argument("--export-terms", type=Path, help="write the complete signed degree-ten support as decimal mask and exponent")
    parser.add_argument("--cubic-fibre-masks", type=Path,
                        help="also compare both projected supports with sq.masks from the repaired cubic fibre system")
    args = parser.parse_args()
    record = json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    require(record["model"] == [6,246], "incorrect height-two model")
    require(len({int(row[6]) for row in record["quartics"]+record["septic"]["rows"]})==217,
            "two quartic norms have the same projected logarithm")
    model, rel, scalars, products, solved = read_model()
    A, D = fraction(rel, products["three"].pow_mod(1<<540, rel), rel.context())
    require(A == products["three"].pow_mod(1<<540, rel)*D % rel, "incorrect shift-540 fraction")
    numerator_degrees = sorted(p.degree() for p, e in A.factor()[1] for _ in range(e))
    denominator_degrees = sorted(p.degree() for p, e in D.factor()[1] for _ in range(e))
    require(numerator_degrees == [1,7,22,108,140,156,181] and
            denominator_degrees == [1,10,15,26,28,51,82,116,136,148], "wrong signed root factors")
    parent, = [p for p, e in D.factor()[1] if p.degree()==10 and e==1]
    require(packed(parent) == int(record["parent"],16), "wrong degree-ten parent")
    root = element(record["subfield_root"])
    require(root**10+root**3+1 == 0, "wrong quadratic-extension embedding")
    embed = [sum((root**i for i in range(10) if m & (1<<i)), F.zero()) for m in range(Q)]
    real = np.array([bits(v) for v in embed], dtype=np.int32)
    restrict = np.full(FIELD_SIZE, -1, dtype=np.int32)
    restrict[real] = np.arange(Q)
    u, denominator = embed[6], T*T+T+embed[246]
    target = K([element(c) for c in record["quintic"]])
    dual = K([v.frobenius(10) for v in target])
    require(target.is_irreducible() and target*dual == K([embed[bits(c)] for c in parent]),
            "wrong relative quintic")
    primary = hermitian_terms([[element(v) for v in row] for row in record["primary"]], target, u, denominator, [1,1,2])
    cubics = {m: e for m,e in primary.items() if m.bit_length()==61}
    require(len(cubics) == 318 and set(cubics.values()) == {1}, "wrong cubic frontier")
    final = Counter({m: Q*e for m,e in primary.items() if m not in cubics})
    for mask, forms in record["secondary"]:
        m = int(mask,16)
        require(cubics.pop(m) == 1, "missing secondary target")
        sub = hermitian_terms(matrix([element(c) for c in forms]), kunpack(m), u, denominator)
        require(all(v.bit_length()<=41 for v in sub), "secondary pencil contains a cubic")
        final.update(sub)
    require(not cubics, "not all primary cubics were eliminated")
    field = Constants()
    index = scalar_indices(field, restrict)
    terms = norm_terms(final, field, restrict)
    hmask = Q*Q+Q+246
    terms[hmask] += 2*(3*Q**2+2*Q*318)
    terms = {m: e for m,e in terms.items() if e}
    signed_rows = "".join(f"{m} {e}\n" for m,e in sorted(terms.items())).encode("ascii")
    digest = sha256(signed_rows).hexdigest()
    require(digest == record["signed_sha256"] and
            Counter((m.bit_length()-1)//10 for m in terms)=={1:286,2:243311,4:164056},
            "incorrect final signed support")
    logs = cofactor_exponents(args.cofactor)
    verified = numeric_quartics(record["quartics"], terms, u, denominator, real, restrict, field, index, logs)
    require(len(verified)==165, "missing numerical quartic")
    # Recover the cofactor logarithms of the B-linear and B-quadratic places.
    # The half factor for a B-linear place follows from W_t=w(T+t)^2.
    label_lookup = {int(v)+Q*Q: i for i,v in enumerate(np.frombuffer(labels(), dtype="<u4"))}
    exponent = 0
    known = {}
    for m, e in terms.items():
        degree = (m.bit_length()-1)//10
        if degree == 1:
            value = logs[index[real[m%Q]]]*pow(2,-1,COFACTOR)
        elif degree == 2:
            value = logs[label_lookup[m]]
        elif m in verified:
            value = verified[m][1]
        else:
            continue
        known[m] = e
        exponent += e*value
    exponent %= COFACTOR
    require(exponent == int(record["known_exponent"]) and gcd(exponent,COFACTOR)==1,
            "incorrect numerical multiplier")
    known_value = signed_product(known, rel, scalars)
    rest = signed_product({m:e for m,e in terms.items() if m not in known}, rel, scalars)
    require(parent.pow_mod(Q**2, rel) == scalars[record["field_scalar"]]*known_value*rest % rel,
            "the signed product fails in the original relative field")
    numerator_linear, = [p for p,e in A.factor()[1] if p.degree()==1]
    denominator_linear, = [p for p,e in D.factor()[1] if p.degree()==1]
    linear_ratio = numerator_linear*denominator_linear.inverse_mod(rel) % rel
    extra, septic_quartics = septic_supplement(record["septic"], A, rel, scalars, u, denominator, real, restrict,
                              field, index, logs, terms.keys()-known.keys(), known_value,
                              int(record["known_coordinate"],16), exponent, solved, linear_ratio)
    require(not verified.keys() & extra.keys(), "overlapping numerical quartic sets")
    verified.update(extra)
    verified[packed(known_value)] = int(record["known_coordinate"],16), exponent
    require(len(verified)==221, "duplicate aggregate or quartic norm input")
    native_checks(args.backend, model, verified)
    bank = cubic_fibre_masks(field,real,restrict)
    require(not bank.intersection(septic_quartics) and not bank.intersection(terms),
            "unexpected overlap with the literal cubic fibre")
    if args.cubic_fibre_masks:
        raw = args.cubic_fibre_masks.read_bytes()
        require(sha256(raw).hexdigest() == "7b5bf668a2a9d07dabcb8e14f0be8b9fd817b1697c7fa94d018d32785731ee88",
                "incorrect cubic-fibre quartic archive")
        require(bank==set(map(int,np.frombuffer(raw,dtype="<u8"))),
                "regenerated quartics differ from the cubic-fibre bank")
    if args.export_terms:
        args.export_terms.write_bytes(signed_rows)
    print("Both complete quartic supports have zero intersection with the 262,144 cubic-fibre masks.")
    print("Degree-ten denominator, all 318 cubic pencils, 165 quartic exponents and "
          "the primitive aggregate passed; 163,891 quartics remain. The septic supplies 52 further "
          "primitive quartic norms. Both updated branch multipliers and the full root multiplier passed.")


if __name__ == "__main__":
    main()
