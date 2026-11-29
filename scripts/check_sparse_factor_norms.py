"""Classify binary primitive polynomials of weight at most five with a sparse GF(8) factor."""
import argparse
import json
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod
from operator import xor
from pathlib import Path

from flint import fmpz

from check_factor_base import irreducible, polynomial


DATA = Path(__file__).resolve().parents[1] / "data" / "sparse-octary-factor-norms.json"


def multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
        b >>= 1
    return value


def coefficient_norm(points, coefficients, modulus):
    """The coordinates of a monomial are its coefficients on the successive exponent gaps."""
    terms = {tuple(0 for _ in points[0]): 1}
    degree = modulus.bit_length() - 1
    for _ in range(degree):
        updated = defaultdict(int)
        for u, value in terms.items():
            for v, c in zip(points, coefficients, strict=True):
                key = tuple(x + y for x, y in zip(u, v, strict=True))
                updated[key] ^= multiply(value, c, modulus)
        terms = {key: val for key, val in updated.items() if val}
        coefficients = [multiply(c, c, modulus) for c in coefficients]
    if any(val != 1 for val in terms.values()):
        raise ArithmeticError("coefficient norm left the binary field")
    return terms.keys()


def primitive_direction(values):
    values = tuple(values)
    scale = gcd(*values)
    if not scale:
        return ()
    if next(x for x in values if x) < 0:
        scale = -scale
    return tuple(x // scale for x in values)


def row_space(rows):
    """Integer representatives of rational reduced echelon rows."""
    matrix = list(rows)
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[pivot], matrix[rank] = matrix[rank], matrix[pivot]
        pivot_row = matrix[rank]
        for j, row in enumerate(matrix):
            if j != rank and row[col]:
                matrix[j] = tuple(pivot_row[col]*x - row[col]*y
                                  for x, y in zip(row, pivot_row, strict=True))
        rank += 1
    return tuple(primitive_direction(row) for row in matrix[:rank])


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        (a, b), (c, d) = rows
        return a*d - b*c
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)


def kernel_ray(rows, dimension):
    """Signed maximal minors. Return the nonnegative primitive ray if it exists."""
    if dimension == 1:
        return (1,)
    vec = tuple((-1)**i * determinant([r[:i] + r[i+1:] for r in rows])
                for i in range(dimension))
    if min(vec) < 0 < max(vec):
        return ()
    return primitive_direction(vec)


def cone_rays(rows, dimension):
    """Extreme rays of the kernel intersected with the nonnegative coordinate orthant."""
    axes = [tuple(int(i == j) for j in range(dimension)) for i in range(dimension)]
    rays = set()
    for fixed in combinations(axes, dimension-1-len(rows)):
        ray = kernel_ray((*rows, *fixed), dimension)
        if ray:
            rays.add(ray)
    # A positive kernel vector exists iff the sum of the extreme rays is positive.
    if not rays or any(max(coords) == 0 for coords in zip(*rays, strict=True)):
        return ()
    return tuple(sorted(rays))


def positive_strata(points):
    dimension = len(points[0])
    hypers = {primitive_direction(difference)
              for a, b in combinations(points, 2)
              if min(difference := tuple(x-y for x, y in zip(a, b, strict=True))) < 0 < max(difference)}
    if dimension == 1:
        return 0, [], {(1,)}
    layer = {((), cone_rays((), dimension))}
    large = []
    for rank in range(1, dimension-1):
        large.extend(rays for _, rays in layer)
        spaces = {space for rows, _ in layer for h in hypers
                  if len(space := row_space((*rows, h))) == rank}
        layer = {(rows, basis) for rows in spaces if (basis := cone_rays(rows, dimension))}
    large.extend(rays for _, rays in layer)
    rays = {ray for rows, _ in layer for h in hypers
            if (ray := kernel_ray((*rows, h), dimension)) and min(ray) > 0}
    return len(hypers), large, rays


@cache
def group_factors(n):
    order = 2**n - 1
    factors = fmpz(order).factor()
    if prod(int(p)**v for p, v in factors) != order or not all(p.is_prime() for p, _ in factors):
        raise ArithmeticError("incorrect group factorization")
    return tuple(int(p) for p, _ in factors)


@cache
def primitive(mask):
    f = polynomial(mask)
    n = f.degree()
    x = polynomial(2)
    return irreducible(f) and all(x.pow_mod((2**n - 1)//p, f) != 1 for p in group_factors(n))


def projected_norms(classes, colors, terms):
    """Count occupied exponents in parallel for all coefficient tuples, using bit sets."""
    images = defaultdict(int)
    for key, bits in zip(classes, terms, strict=True):
        images[key] ^= bits
    all_colors = (1 << len(colors)) - 1
    # After each term, at_least[j] encodes the colors with >=j terms.
    at_least = [all_colors] + [0]*6
    for occupied in images.values():
        for j in range(6, 0, -1):
            at_least[j] |= at_least[j-1] & occupied
    sparse = all_colors ^ at_least[6]
    while sparse:
        bit = sparse & -sparse
        yield colors[bit.bit_length()-1], [key for key, bits in images.items() if bits & bit]
        sparse ^= bit


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def classify(t, check_all_supports=False):
    dimension = t-1
    nodes = [tuple(int(i < j) for i in range(dimension)) for j in range(t)]
    points = sorted({tuple(map(sum, zip(*triple, strict=True)))
                     for triple in combinations_with_replacement(nodes, 3)})
    # In F_2[z]/(z^3+z+1), 2 and 3 represent the two primitive coefficient orbits.
    colors = [(b, *interior, 1) for b in (2, 3) for interior in product(range(1, 8), repeat=t-2)
              if reduce(xor, (b, *interior, 1))]
    terms = [0]*len(points)
    positions = {p: i for i, p in enumerate(points)}
    for i, c in enumerate(colors):
        for point in coefficient_norm(nodes, c, 0b1011):
            terms[positions[point]] |= 1 << i
    nh, large, rays = positive_strata(points)
    for basis in large:
        classes = (tuple(dot(p, r) for r in basis) for p in points)
        if any(projected_norms(classes, colors, terms)):
            raise ArithmeticError("a positive-dimensional family of normalized gaps survived")
    sparse_masks = {}
    for ray in sorted(rays):
        classes = (dot(p, ray) for p in points)
        for coeffs, exps in projected_norms(classes, colors, terms):
            mask = sum(1 << e for e in exps)
            if primitive(mask):
                # Independent univariate multiplication. This uses the exponents themselves.
                support = [sum(ray[:j]) for j in range(t)]
                recovered = coefficient_norm([(n,) for n in support], coeffs, 0b1011)
                if sum(1 << n for (n,) in recovered) != mask:
                    raise ArithmeticError("univariate norm disagrees with the specialized support")
                if hex(mask) in sparse_masks:
                    raise ArithmeticError("duplicate monic factor after conjugacy normalization")
                sparse_masks[hex(mask)] = [support, list(coeffs)]
    if check_all_supports:
        recovered = set()
        for support in combinations(range(1, 3**(t-2)+1), t-1):
            if gcd(*support) != 1:
                continue
            gaps = tuple(y-x for x, y in zip((0, *support[:-1]), support, strict=True))
            classes = (dot(p, gaps) for p in points)
            for _, exponents in projected_norms(classes, colors, terms):
                mask = sum(1 << e for e in exponents)
                if primitive(mask):
                    recovered.add(hex(mask))
        if recovered != set(sparse_masks):
            raise ArithmeticError("bounded direct support enumeration differs from the arrangement")
    totals = {"hyperplanes": nh, "positive_flats_of_dimension_at_least_two": len(large),
              "positive_rays": len(rays), "maximum_ray_sum": max(map(sum, rays))}
    return {"geometry": totals, "primitive": sparse_masks}


def check_collision_witness():
    modulus = 0x211  # z^9+z^4+1
    if not irreducible(polynomial(modulus)):
        raise ArithmeticError("invalid coefficient field")
    terms = coefficient_norm([(0, 0), (0, 1), (1, 0)], [12, 214, 1], modulus)
    mask = reduce(xor, (1 << (3*i+j) for i, j in terms))
    if len(terms) != 33 or mask != sum(1 << i for i in (0, 2, 4, 20, 27)) or not primitive(mask):
        raise ArithmeticError("incorrect degree-27 collision witness")


def check_collision_census():
    source = Path(__file__).with_name("trinomial_norm_collision_census.cpp")
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "census"
        subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        result = subprocess.run([str(binary)], text=True, capture_output=True, check=True)
    census = defaultdict(set)
    for line in result.stdout.splitlines():
        d, m, s, a, b, *exponents = map(int, line.split())
        mask = sum(1 << e for e in exponents)
        if primitive(mask):
            census[d, m, len(exponents)].add(mask)
    expected = {(3, 3, 5): 6, (4, 3, 5): 8, (5, 3, 5): 4, (6, 3, 5): 2,
                (7, 3, 5): 6, (9, 3, 5): 4, (5, 3, 3): 4}
    if {key: len(masks) for key, masks in census.items()} != expected:
        raise ArithmeticError("trinomial collision census differs")
    print("Verified 30 primitive pentanomials and four primitive trinomials in 3 <= m <= d <= 12.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write the regenerated classification to this path")
    parser.add_argument("--collision-census", action="store_true", help="also enumerate all 3 <= m <= d <= 12")
    parser.add_argument("--all-supports", action="store_true", help="audit the arrangement by testing all exponent supports in the proof bound")
    args = parser.parse_args()
    result = {str(t): classify(t, args.all_supports) for t in range(2, 6)}
    check_collision_witness()
    if args.collision_census:
        check_collision_census()
    if args.export:
        args.export.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    if result != json.loads(DATA.read_text()):
        raise ArithmeticError("the independently reconstructed classification differs from the receipt")
    for t, block in result.items():
        counts = Counter(int(k, 16).bit_length()-1 for k in block["primitive"])
        print(f"{t} relative terms: {len(block['primitive'])} primitive outputs; "
              f"binary degree counts {dict(sorted(counts.items()))}; {block['geometry']}")


if __name__ == "__main__":
    main()
