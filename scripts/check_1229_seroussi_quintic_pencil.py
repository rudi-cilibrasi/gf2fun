"""Reconstruct the degree-five descent of an actual Seroussi pencil factor."""

from collections import Counter
import hashlib
import json
from itertools import combinations, permutations
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_hermitian_descent import (F, H0, H1, K, Q, T, bits, coefficient_norm, element,
                                          pencil, product, scalar_groups)
from check_1229_octic_norms import fixed_masks
from check_1229_factor_base_orders import read_table
from check_degree_1229 import COFACTOR, KNOWN
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-seroussi-quintic-pencil.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_parent(mask, root):
    prior = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())
    binary = fmpz_mod_poly_ctx(2)
    f = int(prior["field_modulus"], 16)
    field = fq_default_ctx(modulus=binary([(f >> i) & 1 for i in range(f.bit_length())]), var="u")
    ring = fq_default_poly_ctx(field)
    t = ring.gen()

    def scalar(n):
        return field([(n >> i) & 1 for i in range(n.bit_length())])

    a, b = (ring([scalar(int(c, 16)) for c in prior[key]]) for key in ("a", "b"))
    cubic = ring([scalar(int(c, 16)) for c in prior["cubic"]] + [field.one()])
    h0, h1 = t**5+t**2+1, t**3+t
    def lift(v):
        return sum((c*h0**i*h1**(2-i) for i, c in enumerate(v.coeffs())), ring.zero())
    def bar(v):
        return ring([c**Q for c in v.coeffs()])
    compact, rem = divmod(lift(a)*bar(b)+lift(b)*bar(a), cubic)
    require(rem.is_zero(), "preceding pencil misses its cubic")
    z = scalar(root)
    require(a(z).is_zero() and not b(z).is_zero() and
            ring([(mask >> i) & 1 for i in range(mask.bit_length())])(z).is_zero(),
            "source point or binary minimal polynomial fails")
    source = residual = 0
    seen = set()
    for _ in range(100):
        seen.add(bits(z))
        av, bv = a(z), b(z)
        p = None
        if bv.is_zero():
            require(not av.is_zero(), "preceding pencil has a common root")
            p = b
        elif (av/bv)**Q == av/bv:
            p = a+(av/bv)*b
        for value, side in ((p, "source"), (compact, "residual")):
            if value is None:
                continue
            while value(z).is_zero():
                if side == "source":
                    source += 1
                else:
                    residual += 1
                value = value // (t+z)
        z = z**2
    require(len(seen) == 100 and z == scalar(root) and (source, residual) == (1, 0),
            "incorrect signed multiplicity in the actual Seroussi pencil")


def factor_norm(p):
    return {mask_of(f): int(m) for f, m in coefficient_norm(p).factor()[1]}


def product_at(factors, field):
    result = polynomial(1)
    for mask, m in factors.items():
        result = (result*polynomial(mask).pow_mod(m, field)) % field
    return result


def verify_hermitian_space(p, h):
    triples = tuple(combinations(range(4), 3))
    for rows in triples:
        for cols in triples:
            minor = sum((h[rows[0]][a]*h[rows[1]][b]*h[rows[2]][c]
                         for a, b, c in permutations(cols)), F.zero())
            require(minor.is_zero(), "Hermitian matrix has rank greater than two")
    require(any(h[i][i]*h[j][j] != h[i][j]*h[j][i] for i, j in combinations(range(4), 2)),
            "Hermitian matrix has no nonsingular principal pair")
    r = H0*H1.xgcd(p)[1] % p
    terms = [[r**i*T**j % p for j in range(4)] for i in range(4)]
    images = [terms[i][i] for i in range(4)]
    for i, j in combinations(range(4), 2):
        for c in (F.one(), F.gen()):
            images.append(c*terms[i][j]+c**Q*terms[j][i])
    scalar = F.gen()**(Q+1)
    require(scalar**Q == scalar and len({bits(scalar.frobenius(i)) for i in range(10)}) == 10,
            "incorrect subfield generator")
    pivots = {}
    for image in images:
        for j in range(10):
            v = scalar**j*image
            column = sum(bits(v[i]) << (20*i) for i in range(5))
            while column and column.bit_length() in pivots:
                column ^= pivots[column.bit_length()]
            if column:
                pivots[column.bit_length()] = column
    require(len(pivots) == 100, "the Hermitian divisibility map misses coordinates")


def reconstruct(row, cubic_sources=False):
    target = int(row["binary_target"], 16)
    verify_parent(target, int(row["source_root"], 16))
    p, a, b = (K([element(c) for c in row[key]]) for key in ("quintic", "a", "b"))
    binary = polynomial(target)
    require(p.degree() == 5 and p.is_monic() and p.is_irreducible() and irreducible(binary)
            and coefficient_norm(p) == binary and a.gcd(b).is_one(), "incorrect quintic or pencil")
    m = max(a.degree(), b.degree())
    def homogeneous(v):
        return sum((c*H0**i*H1**(m-i) for i, c in enumerate(v.coeffs())), K.zero())
    def bar(v):
        return K([c**Q for c in v.coeffs()])
    if cubic_sources:
        h = [[element(c) for c in line] for line in row["cubic_source_matrix"]]
        require(len(h) == 4 and all(len(line) == 4 for line in h) and
                all(h[i][j] == h[j][i]**Q for i in range(4) for j in range(4)), "bad Hermitian form")
        verify_hermitian_space(p, h)
        m = 3
        compact = sum((H0**i*H1**(m-i)*K(line) for i, line in enumerate(h)), K.zero())
        source_poly = sum((c*T**(i+Q*j) for i, line in enumerate(h) for j, c in enumerate(line)),
                          K.zero())
        pieces = pencil(h)
        require(product(pieces).monic() == source_poly.monic(), "cubic pencil fails to split")
        expected = [1, 2, 2, 2, 3, 3]
    else:
        require(m == 4, "invalid quartic pencil")
        compact = homogeneous(a)*bar(b)+homogeneous(b)*bar(a)
        pieces = [b, *(a+s*b for s in scalar_groups()[1])]
        expected = [2, 2, 3, 3, 3, 4]
    rest, rem = divmod(compact, p)
    residual_degrees = sorted(f.degree() for f, e in rest.factor()[1] for _ in range(e))
    require(rem.is_zero() and residual_degrees == expected, "compact factorization differs")
    source = Counter()
    require(len(pieces) == Q+1 and all(0 <= f.degree() <= m for f in pieces), "wrong split source")
    for f in pieces:
        source.update(factor_norm(f))
    residual = Counter(factor_norm(rest))
    require(target not in source and target not in residual, "the target recurs")
    fmask, logs = read_table()
    field = polynomial(fmask)
    sn, rn = product_at(source, field), product_at(residual, field)
    h = polynomial(10)
    require((rn*binary % field).pow_mod(Q, field) == h.pow_mod(Q*20*m, field)*sn % field,
            "unprojected binary-field identity fails")
    terms = Counter(source)
    terms.subtract({v: Q*e for v, e in residual.items()})
    terms.update({2: 20*m*Q, 3: 40*m*Q})
    terms = {k: v for k, v in terms.items() if v}
    require(all((k.bit_length()-1)//gcd(k.bit_length()-1, 20) <= m for k in terms),
            "residual bound fails after coefficient norms")
    known = {k: v for k, v in terms.items() if k in logs}
    remaining = Counter((k.bit_length()-1)//gcd(k.bit_length()-1, 20)
                        for k in terms if k not in known)
    fixed = fixed_masks()
    extra = {k for k in terms if k not in known and k in fixed}
    offset = sum(v*logs[k] for k, v in known.items()) % COFACTOR
    pos = product_at({k: v for k, v in known.items() if v > 0}, field)
    neg = product_at({k: -v for k, v in known.items() if v < 0}, field)
    require(pos.pow_mod(KNOWN, field) == polynomial(2).pow_mod(KNOWN*offset, field)*
            neg.pow_mod(KNOWN, field) % field, "known logarithm offset fails")
    digest = hashlib.sha256("".join(f"{k} {terms[k]}\n" for k in sorted(terms)).encode()).hexdigest()
    return terms, {"source_masks": len(source), "compact_masks": len(residual),
                   "base_logs": len(known), "remaining_relative_degrees": dict(sorted(remaining.items())),
                   "additional_fixed_masks": sorted(map(hex, extra)), "known_offset": str(offset),
                   "signed_sha256": digest}


def main():
    row = json.loads(ARCHIVE.read_text())
    for flag, key in ((False, "receipt"), (True, "cubic_source_receipt")):
        _, result = reconstruct(row, cubic_sources=flag)
        require(json.loads(json.dumps(result)) == row[key], "signed census differs")
        print(f"Maximum relative degree {3 if flag else 4}: {result['remaining_relative_degrees']}")


if __name__ == "__main__":
    main()
