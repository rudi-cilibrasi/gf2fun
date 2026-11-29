"""Classify the linear-fractional source for every degree-300 place in the two root quotients."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

from check_1229_cubic_constant_descent import field_context
from check_1229_sieved_quotients import ARCHIVE, require
from check_1229_sparse_cubic_pencils import signed_children
from check_factor_base import polynomial


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h


def scalar(matrix):
    a, b, c, d = matrix
    return b.is_zero() and c.is_zero() and a == d and not a.is_zero()


def power(matrix, exponent, identity):
    result = identity
    while exponent:
        if exponent & 1:
            result = multiply(result, matrix)
        matrix = multiply(matrix, matrix)
        exponent >>= 1
    return result


def triple_map(a):
    """Carry the three conjugates of a to infinity, zero, and one."""
    b = a.frobenius(100)
    c = b.frobenius(100)
    require(c.frobenius(100) == a and b != a, "element has incorrect relative degree")
    return c+a, (c+a)*b, c+b, (c+b)*a


def projective_order(matrix, identity):
    if scalar(matrix):
        return 1
    if matrix[0] == matrix[3]:
        return 2
    if scalar(power(matrix, 1023, identity)):
        order, primes = 1023, (3, 11, 31)
    else:
        order, primes = 1025, (5, 41)
        require(scalar(power(matrix, order, identity)), "unexpected semisimple order")
    for p in primes:
        while order % p == 0 and scalar(power(matrix, order // p, identity)):
            order //= p
    return order


def classify(mask):
    field, ring = field_context(300, mask)
    y = field.gen()
    h = (y**5 + y**2 + 1) / (y**3 + y)
    a, b, c, d = triple_map(h)
    raw = multiply((d, b, c, a), triple_map(y))
    scale = next(v for v in raw if not v.is_zero())
    matrix = tuple(v / scale for v in raw)
    a, b, c, d = matrix
    require(a*d != b*c and a*y + b == h*(c*y + d)
            and all(v.frobenius(100) == v for v in matrix), "invalid cubic projectivity")

    identity = field.one(), field.zero(), field.zero(), field.one()
    norm, conjugate = identity, matrix
    for _ in range(10):
        norm = multiply(norm, conjugate)
        conjugate = tuple(v.frobenius(10) for v in conjugate)
    require(conjugate == matrix, "incorrect Frobenius period")
    order = projective_order(norm, identity)
    if order != 2:
        return order, -1

    t = ring.gen()
    target = (t + y)*(t + y.frobenius(100))*(t + y.frobenius(200))
    compact = (c*t + d)*(t**5 + t**2 + 1) + (a*t + b)*(t**3 + t)
    residual, rem = divmod(compact, target)
    require(rem.is_zero(), "projectivity does not eliminate its prescribed factor")
    residual = residual.monic()
    require(residual.degree() == 3 and residual.gcd(residual.derivative()).is_one(),
            "compact cofactor is not a squarefree cubic")
    linear = (t.pow_mod(1 << 100, residual) + t).gcd(residual).degree()
    require(linear in (0, 1, 3), "unexpected cofactor orbit count")
    return order, linear


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True, help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    require(args.jobs > 0, "positive worker count required")
    archive = json.loads(ARCHIVE.read_text())
    field = polynomial(int(archive["model_modulus_hex"], 16))
    orders = [2, 3, 5, 11, 25, 31, 33, 41, 93, 205, 341, 1023, 1025]
    expected = {
        "seroussi": [2, 3, 8, 6, 26, 27, 16, 31, 59, 160, 302, 602, 816],
        "product": [3, 2, 6, 11, 14, 28, 26, 33, 64, 153, 314, 607, 797],
    }
    for name, counts in expected.items():
        masks = signed_children(name, archive["roots"][name], field, args.dyadic)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(classify, masks, chunksize=8))
        require(Counter(o for o, _ in rows) == dict(zip(orders, counts, strict=True)),
                "projective order census differs")
        quadratic = Counter(v for o, v in rows if o == 2)
        require(quadratic == ({0: 1, 1: 1} if name == "seroussi" else {1: 3}), "compact factors differ")
        print(f"{name}: {len(rows):,} cubics. Complete degree-two reductions: {quadratic[1]}. No split linear source.",
              flush=True)


if __name__ == "__main__":
    main()
