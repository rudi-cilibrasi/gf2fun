"""Verify additional degree-48 reductions in the cubic constant base."""
import argparse
import json
from collections import Counter
from math import gcd
from pathlib import Path

from check_1229_cubic_constant_covers import GROUP, polynomials
from check_1229_cubic_constant_descent import actual_targets, coefficient_norm, field_context, map_polynomials, norm_factors
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def cover_polynomials(row, field, ring, modulus):
    parameters = row["params"]
    if len(parameters) != 4 or any(type(n) is not int or n < 0 for n in parameters):
        raise ValueError("invalid cover parameters")
    infinity = row["family"] == "cover" and parameters[0] == 1 << 24
    if any(n >= 1 << 24 for n in parameters[int(infinity):]):
        raise ValueError("invalid base-field coefficient")
    if not infinity:
        return polynomials(row["family"], parameters, field, ring, modulus)
    a, b, c = (field([(v >> i) & 1 for i in range(24)]) for v in parameters[1:])
    if a.is_zero() or b.is_zero():
        raise ArithmeticError("degenerate polynomial cover")
    t = ring.gen()
    d = c.frobenius(8) + c
    h0, h1 = map_polynomials(t)
    source = a.frobenius(8)*t**512 + b.frobenius(8)*t**256 + a*t**2 + b*t + d
    compact = (a.frobenius(8)*t**2 + b.frobenius(8)*t + d)*h1**2 + a*h0**2 + b*h0*h1
    correction = polynomial(4).pow_mod(2*24*256, modulus)
    return source, compact, correction


def factor_row(row, field, ring, modulus):
    source, compact, correction = cover_polynomials(row, field, ring, modulus)
    t = ring.gen()
    if source.degree() < 1 or (t.pow_mod(1 << 24, source) + t) % source:
        raise ArithmeticError("the source must split with simple roots in the constant field")
    terms = Counter()
    for f, multiplicity in compact.factor()[1]:
        if f.degree() == 1:
            continue
        if f.degree() != 2:
            raise ArithmeticError("compact factor has degree greater than two")
        for binary, count in coefficient_norm(f, 24).factor()[1]:
            if binary.degree() == 48:
                terms[mask_of(binary)] += count * multiplicity
            elif binary.degree() != 16:
                raise ArithmeticError("unexpected binary factor degree")
    if terms != dict(row["terms"]):
        raise ArithmeticError("wrong coefficient-norm multiplicities")
    left = coefficient_norm(compact, 24).pow_mod(256, modulus)
    right = correction * coefficient_norm(source, 24) % modulus
    if left != right:
        raise ArithmeticError("the field product identity failed")
    return terms


def verify_expanded(rows, target, field, ring, modulus, partner=None):
    """Expand a chain for a target or a target-partner product into linear-factor norms."""
    solutions = {}
    for row in rows:
        label = int(row["target"], 16)
        source, compact, _ = cover_polynomials(row, field, ring, modulus)
        source_roots = source.roots()
        if sum(e for _, e in source_roots) != source.degree():
            raise ArithmeticError("incomplete source factorization")
        expression = norm_factors(source_roots, ring)
        compact_roots = compact.roots()
        for mask, exponent in norm_factors(compact_roots, ring).items():
            expression[mask] -= 256 * exponent
        family = row["family"]
        p = row["params"][0]
        expression[2] += 2*24*256 * (2 if family == "cover" else 1)
        if family == "cover" and p != 1 << 24:
            pole = field([(p >> i) & 1 for i in range(24)])
            for mask, exponent in norm_factors([(pole, 1)], ring).items():
                expression[mask] += 2*exponent
        for f, multiplicity in compact.factor()[1]:
            if f.degree() == 1:
                continue
            for binary, count in coefficient_norm(f, 24).factor()[1]:
                mask = mask_of(binary)
                exponent = int(count * multiplicity)
                if mask == label or (label == target and mask == partner):
                    if exponent != 1:
                        raise ArithmeticError("expanded path needs unit target multiplicity")
                elif mask in solutions:
                    for k, e in solutions[mask].items():
                        expression[k] -= exponent*e
                else:
                    raise ArithmeticError("the expanded chain has an unresolved compact norm")
        solutions[label] = {k: e for k, e in expression.items() if e}
        if label == target:
            break
    numerator, denominator = polynomial(1), polynomial(1)
    for mask, exponent in solutions[target].items():
        degree = mask.bit_length()-1
        if 24 % degree or exponent % (24 // degree):
            raise ArithmeticError("the signed factor is not a power of a cubic-base norm")
        value = polynomial(mask).pow_mod(abs(exponent), modulus)
        if exponent > 0:
            numerator = numerator * value % modulus
        else:
            denominator = denominator * value % modulus
    value = polynomial(target)
    if partner is not None:
        value = value * polynomial(partner) % modulus
    if value.pow_mod(256, modulus)*denominator % modulus != numerator:
        raise ArithmeticError("expanded signed product in the original field failed")
    return len(solutions[target])


def check_substitutions(rows, field, ring, modulus):
    reached = set()
    for row in rows:
        label = int(row["target"], 16)
        terms = factor_row(row, field, ring, modulus)
        if terms.keys() - reached != {label} or gcd(256*terms[label], GROUP) != 1:
            raise ArithmeticError("the row does not isolate the stated target")
        reached.add(label)
    return reached


def check(certificate, expand=False):
    model, = (row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
              if row["q"] == 256)
    modulus = polynomial(int(model["modulus_hex"], 16))
    seroussi = polynomial(int(model["sparse_root_hex"]["seroussi"], 16))
    actual, _ = actual_targets(modulus, seroussi)
    field, ring = field_context(24, 0x100001B)
    proof = json.loads(certificate.read_text())
    reached = set()
    if proof["method"] == "substitution":
        reached = check_substitutions(proof["rows"], field, ring, modulus)
    elif proof["method"] == "combination":
        for label, rows in proof["relations"].items():
            target = int(label, 16)
            terms = Counter()
            for row in rows:
                multiplier = int(row["multiplier"])
                for mask, exponent in factor_row(row, field, ring, modulus).items():
                    terms[mask] += multiplier * exponent
            if {k:n % GROUP for k,n in terms.items() if n % GROUP} != {target: 1}:
                raise ArithmeticError("the linear combination does not isolate the target")
            reached.add(target)
    else:
        raise ValueError("unknown proof method")
    claimed = {int(mask, 16): index for mask, index in proof["indices"].items()}
    if not claimed or not claimed.keys() <= reached:
        raise ArithmeticError("claimed Seroussi target was not solved")
    for mask, index in claimed.items():
        if actual.get(mask) != index or seroussi.pow_mod(1 << index, modulus) % polynomial(mask):
            raise ArithmeticError("wrong Seroussi Frobenius occurrence")
    prior = {int(r["target"],16) for r in json.loads((DATA / "degree-1229-cubic-constant-covers.json").read_text())}
    if claimed.keys() & (prior | {0x11CCADF5E544B}):
        raise ArithmeticError("claimed additional factor was already in the preceding certificates")
    historical = {mask for mask in actual if mask.bit_length() == 49} - prior - {0x11CCADF5E544B}
    partial = proof["partial"]
    if len(partial) != 19 or {int(row["target"], 16) for row in partial} != historical:
        raise ArithmeticError("wrong set of historical degree-48 Seroussi factors")
    sizes = Counter()
    for row in partial:
        if row["family"] != "cover":
            raise ArithmeticError("expected an Artin-Schreier cover")
        target = int(row["target"], 16)
        terms = factor_row(row, field, ring, modulus)
        if terms.pop(target, None) != 1 or terms.keys() & historical:
            raise ArithmeticError("a secondary degree-48 factor is another historical input")
        if len(terms) != row["remaining"] or len(terms) > 2 or any(n != 1 for n in terms.values()):
            raise ArithmeticError("unexpected secondary degree-48 factors")
        sizes[len(terms)] += 1
    print(f"Verified the one-row reductions for the 19 inputs, with auxiliary counts {dict(sorted(sizes.items()))}.")
    if expand:
        if set(proof["expanded"]) != set(proof["indices"]):
            raise ArithmeticError("missing expanded product for a claimed target")
        for label, path in proof["expanded"].items():
            mask = int(label, 16)
            ordered = {row["target"]: row for row in proof["rows"]}
            support = verify_expanded([ordered[k] for k in path["path"]], mask, field, ring, modulus)
            if support != path["support"]:
                raise ArithmeticError("incorrect signed norm support")
            print(f"Verified the signed product of {support} cubic-base norms for 0x{mask:x}.")
    for product in proof.get("conditional_products", []):
        label = int(product["target"], 16)
        partner = int(product["partner"], 16)
        rows = product["rows"]
        if not rows or actual.get(label) != product["index"] or label == partner:
            raise ArithmeticError("incorrect conditional Seroussi product")
        preceding = check_substitutions(rows[:-1], field, ring, modulus)
        last = rows[-1]
        terms = factor_row(last, field, ring, modulus)
        if (int(last["target"], 16) != label or
                terms.keys() - preceding != {label, partner} or
                terms[label] != 1 or terms[partner] != 1):
            raise ArithmeticError("the conditional row does not isolate the claimed product")
        if expand:
            support = verify_expanded(rows, label, field, ring, modulus, partner)
            if support != product["support"]:
                raise ArithmeticError("wrong support for the conditional product")
            print(f"Verified {support} cubic-base norms for the conditional product at index {actual[label]}.")
    for alternative in proof.get("alternate_products", []):
        label = int(alternative["target"], 16)
        rows = alternative["rows"]
        if label not in claimed or not rows or int(rows[-1]["target"], 16) != label:
            raise ArithmeticError("unexpected target in an alternate product")
        check_substitutions(rows, field, ring, modulus)
        if expand:
            support = verify_expanded(rows, label, field, ring, modulus)
            if support != alternative["support"]:
                raise ArithmeticError("incorrect alternate signed norm support")
            print(f"Verified the alternate product of {support} cubic-base norms for 0x{label:x}.")
    for mask,j in sorted(claimed.items(),key=lambda item:item[1]):
        print(f"Verified the degree-48 Seroussi factor 0x{mask:x} at Frobenius index {j}.")
    product = proof["product"]
    row = product["row"]
    mask = int(row["target"], 16)
    j = product["index"]
    product_root = polynomial(int(model["sparse_root_hex"]["product"], 16))
    product_actual, _ = actual_targets(modulus, product_root)
    if Counter(k.bit_length()-1 for k in product_actual) != {16: 86, 48: 19}:
        raise ArithmeticError("wrong product-pentanomial orbit census")
    if product_actual.get(mask) != j or product_root.pow_mod(1 << j, modulus) % polynomial(mask):
        raise ArithmeticError("wrong product-pentanomial Frobenius occurrence")
    if row["family"] != "line" or factor_row(row, field, ring, modulus) != {mask: 1}:
        raise ArithmeticError("the product-pentanomial pencil does not isolate its target")
    if expand and verify_expanded([row], mask, field, ring, modulus) != product["support"]:
        raise ArithmeticError("wrong support in the expanded product-pentanomial identity")
    print(f"Verified the degree-48 product-pentanomial factor 0x{mask:x} at Frobenius index {j}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=DATA / "degree-1229-companion-closures.json")
    parser.add_argument("--expand", action="store_true", help="multiply the recorded expanded norm products")
    args = parser.parse_args()
    check(args.certificate, args.expand)
