"""Replay the projective obstruction for the literal degree-44 Seroussi place.

Run with CPython 3.11 and python-flint. Coordinates of the witness matrices are
binary polynomials in the specified root of the literal degree-44 factor.
"""
import json
from math import gcd

from check_1229_height_two_place_halves import require, unpack
from check_1229_seroussi_large_places import packed, read_model
from check_factor_base import DATA


def squarings(value, count, modulus):
    for _ in range(count):
        value = value*value % modulus
    return value


def cross_pair(points, modulus):
    """Homogeneous coordinates of the ordered cross ratio, avoiding inversion."""
    a, b, c, d = points
    require(len(set(map(packed, points))) == 4, "repeated conjugate in cross-ratio test")
    return (a+c)*(b+d) % modulus, (a+d)*(b+c) % modulus


def cross_census(parent, scalars):
    ring = parent.context()
    x = ring.gen()
    roots = [x]
    for _ in range(439):
        roots.append(roots[-1]*roots[-1] % parent)
    require(roots[-1]*roots[-1] % parent == x and len(set(map(packed, roots))) == 440,
            "wrong absolute orbit of the specified root")
    images = [scalars[6]*(z*z+z+scalars[246]).inverse_mod(parent) % parent for z in roots]
    plant = [(z+scalars[9])*(z+scalars[14]).inverse_mod(parent) % parent for z in roots]
    for s in (1, 2, 4, 11):
        indices = [10*s*i for i in range(4)]
        n, d = cross_pair([roots[i] for i in indices], parent)
        a, b = cross_pair([plant[i] for i in indices], parent)
        require((n*b+d*a) % parent == 0, "planted projectivity failed")
        for j in range(440):
            a, b = cross_pair([images[(i+j) % 440] for i in indices], parent)
            require((n*b+d*a) % parent != 0, f"unexpected cross-ratio equality at {(s,j)}")
    return roots, images


def matrix_form(matrix, bits, modulus):
    a, b, c, d = matrix
    A, B, C, D = (squarings(z, bits, modulus) for z in matrix)
    return [(a*C+c*A) % modulus, (a*D+c*B) % modulus,
            (b*C+d*A) % modulus, (b*D+d*B) % modulus]


def compose_with_inverse(other, matrix, modulus):
    a, b, c, d = other
    A, B, C, D = matrix
    return [(a*D+b*C) % modulus, (a*B+b*A) % modulus,
            (c*D+d*C) % modulus, (c*B+d*A) % modulus]


def source_intersection(matrix, conjugate, basis, bits, modulus):
    # In source coordinates z in F_(2^bits), membership in the conjugate
    # subline is a homogeneous quadratic test, binary-linear on the affine part.
    change = compose_with_inverse(conjugate, matrix, modulus)
    a, b, c, d = matrix_form(change, bits, modulus)
    values = [0]
    for v in basis:
        step = packed(((a*v+b+c)*v) % modulus)
        values += [w^step for w in values]
    return values.count(packed(d)) + int(a.is_zero())


def binary_coordinate(mask, root, modulus):
    ring = modulus.context()
    z = ring.zero()
    for i in reversed(range(mask.bit_length())):
        z = z*root % modulus + ((mask >> i) & 1)
    return z


def check_witness(row, parent, roots, images):
    bits = row['frobenius_bits']
    p = 1 << bits
    x = roots[0]
    matrix = [binary_coordinate(int(v, 16), x, parent) for v in row['matrix']]
    a, b, c, d = matrix
    require((a*d+b*c) % parent != 0, "singular witness")
    require(all(squarings(z, 220, parent) == z for z in matrix), "wrong coefficient field")
    uv, u, v, one = matrix_form(matrix, bits, parent)
    beta = images[(10-bits) % 440]
    require(((uv*x+u)*beta+v*x+one) % parent == 0, "witness misses the specified place")
    # A nonzero element with full binary degree bits supplies a basis of the source field.
    seed = x.pow_mod(((1 << 440)-1)//(p-1), parent)
    require(seed.pow_mod(p, parent) == seed and
            all(seed.pow_mod(1 << i, parent) != seed for i in range(1, bits)),
            "source generator lies in a proper subfield")
    basis = [parent.context().one()]
    for _ in range(1, bits):
        basis.append(basis[-1]*seed % parent)
    conjugate = matrix
    intersections = []
    for _ in range(22):
        intersections.append(source_intersection(matrix, conjugate, basis, bits, parent))
        conjugate = [squarings(z, 10, parent) for z in conjugate]
    require(conjugate == matrix and intersections == [p+1] + [0]*21,
            f"wrong source intersection sizes for {p}: {intersections}")
    print(f"Source {p+1:,}: target incidence and 22 pairwise disjoint source conjugates verified. "
          f"All {p+1:,} points yield distinct degree-22 places.")


def check():
    _, field, scalars, _, _ = read_model()
    receipt = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    mask, = [int(z, 16) for d, e, z in receipt['factors'] if (d, e) == (44, 1)]
    parent = unpack(mask, field.context(), scalars)
    require(parent.degree() == 44 and parent.is_irreducible(), "incorrect degree-44 parent")
    roots, images = cross_census(parent, scalars)
    print("All 440 rotations fail over each of B, B², B⁴ and B¹¹; all four positive controls pass.")
    require({gcd(j, 22) for j in range(1, 22)} == {1, 2, 11}, "wrong coefficient stabilizers")
    for d in (1, 2, 11, 22):
        for t in range(1, d+1):
            cost = (22//d)*t*t-t
            loss = t-int(d == 22)
            require(cost >= 2*loss-int((d,t) == (11,1)), "incorrect orbit bound")
    rows = json.loads((DATA/'degree-1229-seroussi-forty-four-projective.json').read_text())
    require([r['frobenius_bits'] for r in rows] == [10, 11], "wrong witness sizes")
    for row in rows:
        check_witness(row, parent, roots, images)


if __name__ == '__main__':
    check()
