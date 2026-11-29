"""Check all smooth subline and finite-fibre equations in the two F4 quintic models.

Build with c++ -O3 -march=native -std=c++17 scripts/check_1229_quintic_subline_relations.cpp -o /tmp/subline-relations.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_quintic_subline_relations.py /tmp/subline-relations.
By default the field multiplication checks cover every supplementary smooth equation. Pass
--all-products to multiply every ordinary circle as well.

model_rows(backend, top, bottom) yields receipts with kind ("C", "A", "V"), b, s,
orbit_length, compact_degree, ordinary, residual_degree, quadratic_label, and
factors (pairs of k-element encoding and positive multiplicity). For smooth
rows filter by residual_degree == 0. The native whitespace-separated format is
kind b s orbit_length compact_degree ordinary residual_degree quadratic_label
factor_count root_1 mult_1 ... . The field modulus is 0x1100b.
"""

import argparse
import subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple

from check_1229_q256_quintic_models import MODELS, N, Q, model_field
from check_factor_base import polynomial


class Constants:
    def __init__(self):
        self.order = Q**2 - 1
        self.exp = [1]
        self.log = [0] * (self.order + 1)
        for j in range(1, self.order):
            z = self.exp[-1] << 1
            self.exp.append(z ^ 0x1100b if z > self.order else z)
            self.log[self.exp[-1]] = j
        if len(set(self.exp)) != self.order:
            raise ArithmeticError("incorrect constant field generator")
        self.exp *= 2
        self.f4 = (0, 1, self.exp[self.order // 3], self.exp[2*self.order // 3])
        self.fourth = [self.power(v, 4) for v in range(Q**2)]
        self.conjugate = [self.power(v, Q) for v in range(Q**2)]
        self.small = [v for v in range(Q**2) if v == self.conjugate[v]]
        self.unit = [self.exp[(Q-1)*j] for j in range(Q+1)]
        self.trace_one = next(v for v in range(Q**2) if v ^ self.conjugate[v] == 1)

    def mul(self, a, b):
        return self.exp[self.log[a] + self.log[b]] if a and b else 0

    def power(self, a, e):
        return self.exp[(self.log[a]*e) % self.order] if a else 0

    def source(self, family, parameter, radius):
        if family == "V":
            return [parameter]
        if family == "C":
            if not radius or self.log[radius] % (Q+1):
                raise ArithmeticError("radius outside the multiplicative norm image")
            root = self.exp[self.log[radius] // (Q+1)]
            return [self.conjugate[parameter] ^ self.mul(root, u) for u in self.unit]
        if family == "A" and self.mul(parameter, self.conjugate[parameter]) == 1:
            inverse = self.power(parameter, -1)
            return [self.mul(inverse, self.mul(self.trace_one, radius) ^ u) for u in self.small]
        raise ArithmeticError("incorrect subline type or direction")


class Norms:
    """N_{kE/H}(x+a), computed from the two actual E/H conjugates."""

    def __init__(self, constants, top, bottom):
        self.constants = constants
        f, omega = model_field(top, bottom)
        self.f = f
        x = polynomial(2)
        xbar = x.pow_mod(1 << N, f)
        one = polynomial(1)
        powers = [one]
        conjugates = [one]
        for _ in range(8):
            powers.append(powers[-1] * x % f)
            conjugates.append(conjugates[-1] * xbar % f)

        def evaluate(coefficients, terms, scalar):
            even = polynomial(0)
            odd = polynomial(0)
            for c, term in zip(coefficients, terms):
                if c & 1:
                    even += term
                if c & 2:
                    odd += term
            return (even + scalar*odd) % f

        self.values = [None] * (Q**2)
        for a in range(Q**2):
            if self.values[a] is not None:
                continue
            orbit = [a]
            z = constants.fourth[a]
            while z != a:
                orbit.append(z)
                z = constants.fourth[z]
            coefficients = [1]
            for root in orbit:
                old = [*coefficients, 0]
                coefficients = [constants.mul(root, t) ^ u for t, u in zip(old, [0, *old])]
            coefficients = [constants.f4.index(c) for c in coefficients]
            value = evaluate(coefficients, powers, omega) * evaluate(coefficients, conjugates, omega+1) % f
            value = value.pow_mod(8 // len(orbit), f)
            for z in orbit:
                self.values[z] = value
        pole_orders = [(0, 3), (1, 1)] if top == 2935 else [(0, 1), (1, 4)]
        self.denominator = self.product(pole_orders).pow_mod(Q, f)

    def product(self, factors):
        value = polynomial(1)
        for z, e in factors:
            term = self.values[z] if e == 1 else self.values[z].pow_mod(e, self.f)
            value = value * term % self.f
        return value

    def check(self, family, parameter, radius, factors):
        source = self.constants.source(family, parameter, radius)
        if len(source) != len(set(source)):
            raise ArithmeticError("source has a repeated affine root")
        lhs = self.product(Counter(source).items()) * self.denominator % self.f
        rhs = self.product(factors).pow_mod(Q, self.f)
        if lhs != rhs:
            raise ArithmeticError(f"field identity fails for {(family, parameter, radius)}")


# (family, residual degree, ordinary circle) -> (coefficient orbits, raw parameters).
EXPECTED = {
    2935: {("A",0,0):(94,663), ("C",0,0):(125,453), ("C",0,1):(4619,30392),
           ("V",0,0):(152,1140), ("A",2,0):(682,5456), ("C",2,0):(43867,350936)},
    1730: {("A",0,0):(22,135), ("C",0,0):(77,281), ("C",0,1):(5228,34912),
           ("V",0,0):(78,555), ("A",2,0):(213,1704), ("C",2,0):(49720,397760),
           ("V",2,0):(678,5424)},
}


SMOOTH_DIGESTS = {
    2935: "8c3d4ca533848710f51a1e35ee7efeed7fc137ca7e23ac3dc56e21468f32f266",
    1730: "01a62b6a78c82ba72b31f86fdf2d6a8e3b072f2ea12bc10133c0919192990222",
}


def smooth_digest(rows):
    """SHA-256 of kind b s root:multiplicity ... lines sorted by kind, b and s."""
    digest = sha256()
    for kind, b, s, factors in sorted(rows):
        fields = [kind, str(b), str(s), *(f"{z}:{e}" for z, e in sorted(factors))]
        digest.update((" ".join(fields) + "\n").encode("ascii"))
    return digest.hexdigest()


class Receipt(NamedTuple):
    kind: str
    b: int
    s: int
    orbit_length: int
    compact_degree: int
    ordinary: int
    residual_degree: int
    quadratic_label: int
    factors: tuple


def model_rows(backend, top, bottom):
    """Yield the native geometric receipts, including smooth and one-quadratic rows."""
    with subprocess.Popen([Path(backend).resolve(), str(top), str(bottom)], stdout=subprocess.PIPE,
                          text=True) as process:
        for line in process.stdout:
            kind, *tokens = line.split()
            b, s, length, degree, ordinary, residual, label, count, *roots = map(int, tokens)
            factors = tuple(zip(roots[::2], roots[1::2]))
            if len(roots) != 2*count or residual + sum(e for _, e in factors) != degree:
                raise ArithmeticError("incorrect compact factor degrees")
            yield Receipt(kind, b, s, length, degree, ordinary, residual, label, factors)
        if process.wait():
            raise ArithmeticError("geometric enumeration failed")


def verify(backend, constants, top, bottom, all_products):
    norms = Norms(constants, top, bottom)
    counts, parameters = Counter(), Counter()
    labels = set()
    checked = 0
    smooth_rows = []
    for row in model_rows(backend, top, bottom):
        key = row.kind, row.residual_degree, row.ordinary
        counts[key] += 1
        parameters[key] += row.orbit_length
        if row.residual_degree:
            if row.residual_degree != 2 or row.quadratic_label in labels:
                raise ArithmeticError("shared or unexpected residual factor")
            labels.add(row.quadratic_label)
        else:
            smooth_rows.append((row.kind, row.b, row.s, row.factors))
            if all_products or not row.ordinary:
                norms.check(row.kind, row.b, row.s, row.factors)
                checked += 1
    if smooth_digest(smooth_rows) != SMOOTH_DIGESTS[top]:
        raise ArithmeticError("incorrect normalized smooth parameters or factors")
    if {k: (n, parameters[k]) for k, n in counts.items()} != EXPECTED[top]:
        raise ArithmeticError("incorrect subline census")
    smooth = sum(n for (_, residual, _), n in counts.items() if not residual)
    print(f"{(top,bottom)}: {smooth} smooth equations, {len(labels)} distinct one-quadratic "
          f"residuals, {checked} original-field products checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--all-products", action="store_true")
    args = parser.parse_args()
    constants = Constants()
    for top, bottom in MODELS:
        verify(args.backend, constants, top, bottom, args.all_products)


if __name__ == "__main__":
    main()
