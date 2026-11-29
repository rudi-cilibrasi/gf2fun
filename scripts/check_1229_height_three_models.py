"""Verify both q=512 cubic models, their split-pole fibres and actual sparse-root reductions."""

import argparse
import gzip
import json
import subprocess
from collections import Counter
from pathlib import Path

from check_1229_cubic_constant_descent import field_context
from check_1229_height_two import binary_polynomial, scalar
from check_factor_base import DATA
from period_coordinate import CANDIDATES, DEGREE, mask_of, period_polynomial

Q = 512
CONSTANT_MODULUS = 0x211
MODELS = DATA / "degree-1229-q512-height-three-models.json.gz"


def fibre_counts(models):
    """Count individual k-points before identifying conjugate points and conjugate targets."""
    order = Q*Q-1
    powers, logs = [0]*order, [0]*(order+1)
    element = 1
    for exponent in range(order):
        powers[exponent], logs[element] = element, exponent
        element <<= 1
        if element > order:
            element ^= 0x41403
    if element != 1 or len(set(powers)) != order:
        raise ArithmeticError("the 18-bit constant generator is not primitive")

    def multiply(left, right):
        return powers[(logs[left]+logs[right]) % order] if left and right else 0

    def evaluate(mask, value):
        result = 0
        for j in reversed(range(mask.bit_length())):
            result = multiply(result, value) ^ ((mask >> j) & 1)
        return result

    theta = min(t for t in powers[::Q+1] if not evaluate(CONSTANT_MODULUS, t))
    first, second = (evaluate(row["e"], theta) for row in models)
    orbit = {powers[((1 << j)*logs[first]) % order] for j in range(9)}
    if second in orbit or powers[(-logs[second]) % order] in orbit:
        raise ArithmeticError("the pole-ratio orbits coincide")
    for row in models:
        u, e = (evaluate(row[name], theta) for name in ("u", "e"))
        sizes = bytearray(order+1)
        for t in range(order+1):
            denominator = multiply(multiply(t, t^1), t^e)
            if denominator:
                sizes[powers[(logs[u]-logs[denominator]) % order]] += 1
        if sizes[0] or sum(sizes) != order-2:
            raise ArithmeticError("incorrect finite pole or zero fibre")
        real, pairs = Counter(), Counter()
        for t in range(1, order+1):
            conjugate = powers[(Q*logs[t]) % order]
            if t == conjugate:
                real[sizes[t]] += 1
            elif t < conjugate:
                if sizes[t] != sizes[conjugate]:
                    raise ArithmeticError("conjugate fibre sizes differ")
                pairs[sizes[t]] += 1
        if real != {0:171, 2:1, 3:339} or pairs != {0:43605, 1:65536, 3:21675}:
            raise ArithmeticError("incorrect cubic fibre counts")


def verify_circle(record, roots, g, field, ring, u, h):
    x = ring.gen()
    name, j = record["sparse_root"], record["frobenius"]
    target = ring([scalar(v, field) for v in record["quartic"]]+[field.one()])
    b0, b1, d = (scalar(record[key], field) for key in ("b0", "b1", "d"))
    if (target.degree() != 4 or not target.is_irreducible() or not 0 <= j < DEGREE
            or roots[name].pow_mod(1 << j, g) % target
            or d == b0**2+b0*b1+b1**2):
        raise ArithmeticError("invalid actual quartic or norm circle")

    image = u*h.inverse_mod(target)
    if image.pow_mod(Q*Q, target) == image:
        raise ArithmeticError("the selected quartic already lies in the rational fibre list")

    # In k=B[omega] with omega²+omega+1=0, norm(A+omega C)=A²+AC+C².
    def norm(a, c):
        return a*a+a*c+c*c

    d0 = (x+b0)*u+((b0+b1)*x+d)*h
    d1 = b1*(u+x*h)
    compact = norm(d0, d1)
    residual, remainder = divmod(compact, target)
    shape = sorted(f.degree() for f, m in residual.factor()[1] for _ in range(m))
    if remainder or shape != record["residual_degrees"] or any(2 % e for e in shape):
        raise ArithmeticError("the remaining compact factors do not split in k")
    s0 = x**(Q+1)+b0*x+(b0+b1)*x**Q+d
    s1 = b1*(x+x**Q)
    source = norm(s0, s1)
    remaining = source
    while remaining.degree() > 0:
        small = remaining.gcd(x.pow_mod(Q*Q, remaining)+x)
        if small.degree() <= 0:
            raise ArithmeticError("an unsupported circle factor remains")
        remaining //= small
    y = x.pow_mod(Q, g)
    if compact.pow_mod(Q, g) != (h(y)**2*source) % g:
        raise ArithmeticError("the unprojected circle identity failed")
    return f"{name} at {j} with residual degrees {shape}"


def verify_model(row, original, period_mask):
    field, ring = field_context(9, CONSTANT_MODULUS)
    x = ring.gen()
    packed = int(row["relative_modulus_packed_hex"], 16)
    g = ring([scalar((packed >> (9*i)) & 511, field) for i in range(DEGREE+1)])
    u, e = (scalar(row[name], field) for name in ("u", "e"))
    h = x*(x+1)*(x+e)
    y = x.pow_mod(Q, g)
    if (packed >> (9*(DEGREE+1)) or g.degree() != DEGREE or not g.leading_coefficient().is_one()
            or not g.is_irreducible() or e == 0 or e == 1 or not u
            or (x*h(y)-u) % g):
        raise ArithmeticError("invalid q=512 cubic Frobenius model")

    conjugate, product = g, ring.one()
    for j in range(9):
        if j and conjugate == g:
            raise ArithmeticError("the relative modulus has a short conjugacy orbit")
        product *= conjugate
        conjugate = ring([v*v for v in conjugate])
    absolute = binary_polynomial(int(row["binary_modulus_hex"], 16), ring)
    if conjugate != g or product != absolute or product.degree() != 9*DEGREE:
        raise ArithmeticError("the relative and binary moduli differ")

    def coordinate(encoded):
        return binary_polynomial(int(encoded, 16), ring) % g

    if coordinate(row["constant_generator_hex"]) != ring([field.gen()]):
        raise ArithmeticError("inconsistent constant generator")
    base = coordinate(row["certified_generator_hex"])
    period = coordinate(row["period_hex"])
    old = binary_polynomial(int(original["modulus_hex"], 16), ring)
    old_period = binary_polynomial(int(original["period_hex"], 16), ring)
    if (old.compose_mod(base, g) or old_period.compose_mod(base, g) != period
            or binary_polynomial(period_mask, ring).compose_mod(period, g)):
        raise ArithmeticError("the certified generator or common Gauss period failed")
    roots = {}
    for name, taps in CANDIDATES.items():
        root = coordinate(row["sparse_root_hex"][name])
        old_root = binary_polynomial(int(original["sparse_root_hex"][name], 16), ring)
        if (old_root.compose_mod(base, g) != root
                or 1+sum((root.pow_mod(i, g) for i in (*taps, DEGREE)), ring.zero())):
            raise ArithmeticError(f"invalid transported {name} root")
        roots[name] = root
    checks = [verify_circle(circle, roots, g, field, ring, u, h) for circle in row["actual_circles"]]
    if not checks:
        raise ArithmeticError("missing actual circle reduction")
    print(f"Cubic model ({row['u']}, {row['e']}) verified. " + ". ".join(checks), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, help="run the compiled height-three constant-field census verifier")
    args = parser.parse_args()
    with gzip.open(MODELS, "rt") as stream:
        data = json.load(stream)
    rows = data["models"]
    if (data["q"] != Q or int(data["constant_modulus_hex"], 16) != CONSTANT_MODULUS
            or [(r["u"], r["e"]) for r in rows] != [(363,10),(208,12)]):
        raise ArithmeticError("incorrect model list")
    original, = (r for r in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if r["q"] == 1024)
    cert = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    if cert["modulus_hex"] != original["modulus_hex"]:
        raise ArithmeticError("the reference field differs from the primitive certificate")
    for row in rows:
        verify_model(row, original, mask_of(period_polynomial(DEGREE)))
    fibre_counts(rows)
    print("Both fibre counts passed. Each model has 22,016 independent linear-base rows and 109,312 additional polynomial pivots.")
    if args.census:
        subprocess.run([str(args.census.resolve())], check=True)


if __name__ == "__main__":
    main()
