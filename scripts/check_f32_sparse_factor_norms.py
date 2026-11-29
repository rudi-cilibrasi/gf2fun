"""Classify all primitive binary trinomials and pentanomials with a GF(32) factor of weight <= 4."""
import argparse
import json
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from operator import xor
from pathlib import Path

from check_factor_base import irreducible, polynomial
from check_sparse_factor_norms import coefficient_norm, multiply, primitive, projected_norms


MODULUS = 0x25  # w^5+w^2+1
DATA = Path(__file__).resolve().parents[1] / "data" / "f32-sparse-factor-norms.json"


def constant_representatives():
    if not irreducible(polynomial(MODULUS)):
        raise ArithmeticError("invalid GF(32) modulus")
    seen = set()
    result = []
    # The group of order 31 is prime, so every nonzero constant other than 1 is primitive.
    for b in range(2, 32):
        if b in seen:
            continue
        result.append(b)
        v = b
        while v not in seen:
            seen.add(v)
            v = multiply(v, v, MODULUS)
        if v != b:
            raise ArithmeticError("incorrect Frobenius orbit")
    if seen != set(range(2, 32)) or len(result) != 6:
        raise ArithmeticError("incomplete primitive-constant orbits")
    return result


def classify(t, constants):
    nodes = [tuple(int(i < j) for i in range(t-1)) for j in range(t)]
    sums = sorted({tuple(map(sum, zip(*points, strict=True)))
                   for points in combinations_with_replacement(nodes, 5)})
    colors = [(b, *middle, 1) for b in constants for middle in product(range(1, 32), repeat=t-2)
              if reduce(xor, (b, *middle, 1))]
    terms = dict.fromkeys(sums, 0)
    for i, c in enumerate(colors):
        for point in coefficient_norm(nodes, c, MODULUS):
            terms[point] |= 1 << i

    norms = {}
    for support in combinations(range(1, 5**(t-2)+1), t-1):
        if gcd(*support) != 1:
            continue
        gaps = tuple(y-x for x, y in zip((0, *support[:-1]), support, strict=True))
        images = (sum(x*y for x, y in zip(v, gaps, strict=True)) for v in sums)
        for c, exponents in projected_norms(images, colors, terms.values()):
            mask = sum(1 << n for n in exponents)
            if not primitive(mask):
                continue
            direct = coefficient_norm([(n,) for n in (0, *support)], c, MODULUS)
            if sum(1 << n for (n,) in direct) != mask or hex(mask) in norms:
                raise ArithmeticError("inconsistent specialized norm or repeated primitive factor")
            norms[hex(mask)] = [[0, *support], list(c)]
    return norms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write the complete regenerated classification")
    args = parser.parse_args()
    constants = constant_representatives()
    result = {str(t): classify(t, constants) for t in (2, 3, 4)}
    if args.export:
        args.export.write_text(json.dumps(result, separators=(",", ":"), sort_keys=True) + "\n")
    if result != json.loads(DATA.read_text()):
        raise ArithmeticError("incomplete or incorrect degree-five classification")
    for t, witnesses in result.items():
        profile = Counter((int(m, 16).bit_length()-1, int(m, 16).bit_count()) for m in witnesses)
        print(f"{len(witnesses)} primitive norms from {t}-term factors; (degree, weight) counts {dict(sorted(profile.items()))}.")


if __name__ == "__main__":
    main()
