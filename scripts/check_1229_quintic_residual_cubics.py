"""Replay the three cubic residuals of the actual Seroussi quintic pencil.

Pass --census to enumerate all three projective determinant planes and check
their complete compact-cofactor profiles. The default verifies the selected
factorizations, unprojected identities and two numerical logarithms.
"""
import argparse
import gc
import json
from collections import Counter, defaultdict
from math import gcd

from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import (
    H0, H1, K, Q, binary_factors, coefficient_norm, element, matrix, numerator, relation, scalar_groups,
)
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from find_1229_hermitian_descent import Constants, divisibility_space, rank_two_plane, smooth_plane
import find_1229_hermitian_descent as finder

ARCHIVE = DATA / "degree-1229-quintic-residual-cubics.json"


def residual_targets():
    parent = json.loads((DATA / "degree-1229-seroussi-quintic-pencil.json").read_text())
    quintic, a, b = (K([element(c) for c in parent[k]]) for k in ("quintic","a","b"))
    def lift(v):
        return sum((c*H0**i*H1**(4-i) for i,c in enumerate(v.coeffs())), K.zero())
    def twisted(v):
        return K([c**Q for c in v.coeffs()])
    residual, remainder = divmod(lift(a)*twisted(b) + lift(b)*twisted(a), quintic)
    if not remainder.is_zero():
        raise ArithmeticError("the quintic does not divide the compact numerator")
    return {mask for f,e in residual.factor()[1] if f.degree()==3 and e==1
            for mask in binary_factors(coefficient_norm(f))}


def profile(t, constants):
    basis = divisibility_space(t)
    if len(basis) != 3:
        raise ArithmeticError("the divisibility equations do not define a plane")
    counts = Counter()
    for values in rank_two_plane(basis,constants):
        h = matrix([element(v) for v in values])
        if not any(h[i][i]*h[j][j] != h[i][j]*h[j][i] for i in range(3) for j in range(i)):
            continue
        rest, rem = divmod(numerator(h),t)
        if not rem.is_zero() or rest.is_zero():
            raise ArithmeticError("invalid rank-two member")
        counts[max((p.degree() for p,_ in rest.factor()[1]),default=0)] += 1
    return smooth_plane(basis), dict(counts)


def verify(census=False):
    archive = json.loads(ARCHIVE.read_text())
    model, log_table = read_table()
    field = polynomial(model)
    base = polynomial(2).pow_mod(KNOWN,field)
    targets = residual_targets()
    if len(targets)!=3 or targets!={int(r["target"],16) for r in archive["cubics"]}:
        raise ArithmeticError("incorrect incidence with the parent quintic pencil")
    numerical = {int(k,16):int(v) for k,v in archive["terminal_logs"].items()}
    for k,e in numerical.items():
        value = polynomial(k)
        if (not 0<=e<COFACTOR or gcd(e,COFACTOR)!=1
                or base.pow_mod(e,field)!=value.pow_mod(KNOWN,field)
                or any(value.pow_mod(GROUP//p,field)==1 for p in PRIMES)):
            raise ArithmeticError("the projected logarithm or a factor-order test failed")
    constants = Constants() if census else None
    for record in archive["cubics"]:
        target = int(record["target"],16)
        for pencil in record["pencils"]:
            row = pencil["row"]
            coefficients = relation(target,row)
            quad = {k for k in coefficients if (k.bit_length()-1)//gcd(k.bit_length()-1,20)==2}
            if (len(quad)!=pencil["quadratics"] or quad & numerical.keys()!={int(k,16) for k in pencil["terminal_hits"]}
                    or set(coefficients)-quad-log_table.keys()):
                raise ArithmeticError("incorrect terminal degrees or known factors")
            # In these simple-target equations multiplication by q recovers
            # the exact small signed exponents of the unprojected field identity.
            groups = defaultdict(lambda: polynomial(1))
            for k,c in coefficients.items():
                signed = (Q*c+COFACTOR//2)%COFACTOR-COFACTOR//2
                if abs(signed)>81920:
                    raise ArithmeticError("unexpected multiplicity")
                groups[signed] = groups[signed]*polynomial(k)%field
            left, right = polynomial(target).pow_mod(Q,field), polynomial(1)
            for exponent, product in groups.items():
                factor = product.pow_mod(abs(exponent),field)
                if exponent>0:
                    right = right*factor%field
                else:
                    left = left*factor%field
            if left != right:
                raise ArithmeticError("the unprojected cubic identity failed")
        if census:
            t = K([element(v) for v in record["pencils"][0]["row"]["relative_factor"]])
            smooth, counts = profile(t,constants)
            if smooth!=record["smooth_plane"] or counts!={int(k):v for k,v in record["plane_counts"].items()}:
                raise ArithmeticError("the determinant-plane census differs")
        p = record["pencils"][0]
        print(f"{target:#x}: {p['quadratics']-len(p['terminal_hits'])} unresolved relative quadratics.")
    print(f"Verified all three compact cubic targets and {len(numerical)} primitive terminal factors.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census",action="store_true")
    try:
        verify(parser.parse_args().census)
    finally:
        # Release cached field elements before their FLINT context is finalized.
        scalar_groups.cache_clear()
        gc.collect()
        del finder.K, finder.F, H0, H1, K
