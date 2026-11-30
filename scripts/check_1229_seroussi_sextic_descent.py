"""Verify two cubic descents in the (6,246) Seroussi complement.

Use CPython 3.11 with NumPy and python-flint 0.9.0.
Supply --cofactor logs-C.npz to obtain the cofactor exponents of four
individual quartics, the signed base contributions, and the original
four-factor offset in the j=275 equation. --output writes these results.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import struct

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial, scalar
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import F, K, T, Q, bits, element, matrix, pencil, product
from check_1229_weight99_fractions import norm_map
from check_degree_1229 import COFACTOR, GROUP
from check_factor_base import DATA, polynomial


RECEIPT = DATA / "degree-1229-seroussi-sextic-pencils.json"


def conjugate(poly):
    return K([c**Q for c in poly])


def quadratic_label(poly):
    a = (bits(poly[1]) << 20) + bits(poly[0])
    b = (bits(poly[1]**Q) << 20) + bits(poly[0]**Q)
    return min(a,b)


def quadratic(label):
    return T*T + element(label >> 20)*T + element(label % (1 << 20))


def check(cofactor=None):
    archive = json.loads(RECEIPT.read_text())
    models = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    model, = [r for r in models["models"] if (r["u"],r["v"]) == (6,246)]
    theta = element(models["constant_generator_in_quadratic_extension"])
    embed = [binary_polynomial(i, K)(theta) for i in range(Q)]
    restrict = {bits(c):i for i,c in enumerate(embed)}
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    constants = [scalar(i,base) for i in range(Q)]

    def unpack(mask):
        return ring([constants[(mask >> i) % Q] for i in range(0,mask.bit_length(),10)])

    def to_base(poly):
        return ring([constants[restrict[bits(a)]] for a in poly])

    field = unpack(int(model["relative_modulus_packed_hex"],16))
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"],16),ring) % field
    gen = binary_polynomial(int(model["certified_generator_hex"],16),ring) % field
    require(1+sum((root.pow_mod(i,field) for i in (2,6,15,1229)),ring.zero()) == 0, "wrong root")
    quartic, = [r for r in json.loads((DATA/"degree-1229-height-two-sparse-pencils.json").read_text())
                if (r["u"],r["v"],r["root"],r["j"]) == (6,246,"seroussi",643)]
    comp, rem = divmod(root.pow_mod(1<<643,field),ring([constants[i] for i in quartic["p"]]))
    require(rem.is_zero() and comp.degree()==1224, "wrong literal complement")
    a,b,c,d = field,comp.pow_mod(1<<275,field),ring.zero(),ring.one()
    while b.degree() > 1220:
        quotient,rem = divmod(a,b)
        a,b,c,d = b,rem,d,c+quotient*d
    require(b == comp.pow_mod(1<<275,field)*d % field, "wrong j=275 fraction")
    denom, numer = d,b
    norm = norm_map(ring,field)
    field_2 = polynomial(int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"],16))
    w0row, = [r for r in json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())["elements"]
              if r["name"] == "W0"]
    modulus = 36871 if cofactor is None else COFACTOR
    w0 = polynomial(int(w0row["power_basis_hex"],16)).pow_mod(GROUP//modulus,field_2)
    bank = [v for v, in struct.iter_unpack("<I",labels())]
    index = {v:i for i,v in enumerate(bank)}
    small = [v for v, in struct.iter_unpack("<H",gzip.decompress(
        (DATA/"degree-1229-height-two-radon-36871.bin.gz").read_bytes()))]
    logs = cofactor_exponents(cofactor) if cofactor is not None else small
    require(len(logs)==len(bank) and logs[0]==1, "wrong scalar logs")

    def scalar_index(z):
        return index[Q*restrict[bits(z+z**Q)]+restrict[bits(z*z**Q)]]

    def scalar_norm(j):
        mask = bank[j]
        return ring([constants[mask%Q],constants[mask//Q],constants[1]])

    def value(terms, polynomials):
        groups = defaultdict(list)
        for j,e in terms.items():
            if e:
                groups[e].append(polynomials(j))
        total = ring.one()
        for e,group in groups.items():
            p = product(group) % field
            if e < 0:
                p = p.inverse_mod(field)
            total = total*p.pow_mod(abs(e),field) % field
        return total

    def exponent(terms, vector, mod):
        return sum(e*vector[j] for j,e in terms.items()) % mod

    def divide_up_to_constant(left,right):
        ratio = left*right.inverse_mod(field)%field
        return ratio.degree()==0

    w0_embedded = binary_polynomial(int(w0row["power_basis_hex"],16),ring).compose_mod(gen,field)
    projected_anchor = w0_embedded.pow_mod(GROUP//modulus,field)

    def check_known(product_value, e):
        require(norm(product_value).pow_mod(GROUP//modulus,field) == projected_anchor.pow_mod(e,field),
                "incorrect signed numerical offset in the original field")
        return sum(bits(v) << (10*i) for i,v in enumerate(product_value))

    def small_factors(signed_polys):
        terms = Counter()
        actual = ring.one()
        places = {}
        for sign, poly in signed_polys:
            for factor,mult in poly.factor()[1]:
                degree = factor.degree()
                if degree > 2:
                    continue
                if degree == 1:
                    i = scalar_index(embed[bits(factor[0])])
                    coefficient = pow(2,-1,modulus)
                else:
                    roots = K([embed[bits(x)] for x in factor]).roots()
                    require(len(roots)==2,"nonsplitting base quadratic")
                    i = scalar_index(roots[0][0])
                    coefficient = 1
                term = factor if sign>0 else factor.inverse_mod(field)
                actual = actual*term.pow_mod(mult,field)%field
                terms[i] += coefficient*sign*mult
                mask = sum(bits(v) << (10*j) for j,v in enumerate(factor))
                places[hex(mask)] = {"weight":sign*mult,"log":str(coefficient*logs[i]%modulus)}
        offset = exponent(terms,logs,modulus)
        packed = check_known(actual,offset)
        return offset,places,packed

    known275, places275, poly275 = small_factors(((1,numer),(-1,denom)))
    known_literal, places_literal, poly_literal = small_factors(((1,comp),))
    require(len(places275)==4 and len(places_literal)==3,"missing original small factors")
    if cofactor is None:
        require((known275,known_literal)==(5186,15381),"incorrect calibration offsets")
    print(f"j=275 and literal signed base offsets modulo {modulus}: {known275}, {known_literal}",flush=True)
    output = {"known_j275":str(known275),"known_literal":str(known_literal),"modulus":str(modulus),
              "small_j275":places275,"small_literal":places_literal,"parents":{},
              "offset_polynomials":{"j275":hex(poly275),"literal":hex(poly_literal)}}
    h = T*T+T+embed[246]
    for name,row in archive.items():
        target = K([element(t) for t in row["relative_factor"]])
        baseplace = unpack(int(row["target_mask"],16))
        require(target.degree()==3 and target.is_irreducible() and baseplace.is_irreducible(),
                "invalid target")
        multiple = 2 if name=="cubic" else 1
        require(to_base(target*conjugate(target))==baseplace**multiple and
                ((comp if name=="cubic" else denom)%baseplace).is_zero(), "missing actual factor")
        H = matrix([element(t) for t in row["hermitian"]])
        source = sum((z*T**(i+j*Q) for i,r in enumerate(H) for j,z in enumerate(r)),K.zero())
        pieces = pencil(H)
        require(product(pieces).monic()==source.monic(), "incorrect source pencil")
        compact = sum((z*embed[6]**i*h**(2-i)*T**j for i,r in enumerate(H) for j,z in enumerate(r)),K.zero())
        rest,rem = divmod(compact,target)
        require(rem.is_zero() and not (rest%target).is_zero(), "wrong compact target")
        linear,quads = Counter({0:-2}), Counter()
        for polys,side in ((pieces,1),([rest],-Q)):
            for f in polys:
                for prime,m in f.factor()[1]:
                    if prime.degree()==1:
                        linear[scalar_index(prime[0])] += side*m
                    else:
                        require(prime.degree()==2,"unexpected place in cubic descent")
                        quads[quadratic_label(prime)] += side*m
        quads = {key:z for key,z in quads.items() if z}
        require(len(quads)==row["nonlinear"],"incorrect number of primary quartics")
        combined = Counter({k:Q*e for k,e in linear.items()})
        exponents = {}
        for pivot in row["pivots"]:
            label = int(pivot["label"],16)
            weight = quads.pop(label)
            place = quadratic(label)
            wb = to_base(place*conjugate(place))
            require(place.is_irreducible() and wb == unpack(int(pivot["polynomial"],16)), "wrong quartic")
            a,b,c = [element(v) for v in pivot["secondary"]]
            require(a==a**Q and c==c**Q and a*c!=b*b**Q, "degenerate secondary circle")
            s = a*T**(Q+1)+b*T+b**Q*T**Q+c
            lines = pencil(matrix([c,a,b**Q]))
            require(product(lines).monic()==s.monic(),"incorrect secondary source")
            re,rem = divmod((a*T+b)*embed[6]+(b**Q*T+c)*h,place)
            require(not re.is_zero() and rem.is_zero() and re.degree()<=1, "wrong quartic pivot")
            terms=Counter({0:-1})
            for line in lines:
                if line.degree()==1:
                    terms[scalar_index(line[0]/line[1])]+=1
            if re.degree()==1:
                terms[scalar_index(re[0]/re[1])]-=Q
            require(exponent(terms,small,36871)*pow(Q,-1,36871)%36871 == pivot["log_36871"],
                    "wrong calibration exponent")
            e = exponent(terms,logs,modulus)*pow(Q,-1,modulus)%modulus
            coord=int(pivot["coordinate"],16)
            require(binary_polynomial(coord,ring).compose_mod(gen,field)==norm(wb)
                    and polynomial(coord).pow_mod(GROUP//modulus,field_2)==w0.pow_mod(e,field_2),
                    "incorrect quartic norm exponent")
            exponents[pivot["polynomial"]]=str(e)
            combined.update({k:weight*z for k,z in terms.items()})
        require(len(quads)==row["remaining"],"incorrect remaining count")
        lhs = baseplace.pow_mod(Q*Q*multiple,field)
        rhs = value(combined,scalar_norm)*value({k:Q*e for k,e in quads.items()},
              lambda k:to_base(quadratic(k)*conjugate(quadratic(k)))) % field
        require(divide_up_to_constant(lhs,rhs),"incorrect final signed field identity")
        coord=int(row["target_coordinate"],16)
        require(binary_polynomial(coord,ring).compose_mod(gen,field)==norm(baseplace),
                "incorrect target coordinate")
        off=exponent(combined,logs,modulus)
        packed = check_known(value(combined,scalar_norm),off)
        output["offset_polynomials"][name]=hex(packed)
        print(f"{name}: {len(exponents)} checked quartic logarithms, {len(quads)} pending; "
              f"normalized known exponent {off}.",flush=True)
        output["parents"][name]={"quartics":exponents,"offset":str(off),"target_multiplier":Q*Q*multiple}
    return output


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cofactor",type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    result=check(args.cofactor)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
