"""Check the genus-three pencils over F8 and their sparse and primitive fibres."""

import json
from itertools import permutations
from math import gcd, prod
from pathlib import Path

import numpy as np
from flint import fmpz_mod_poly_ctx, fmpz_poly, fq_default_ctx, fq_default_poly_ctx
from sympy import groebner, symbols

from check_degree_1229 import GROUP, N, PRIMES

DATA = Path(__file__).resolve().parents[1] / "data"
# Coefficients in increasing powers of X, one row per power of Y.
COLUMNS = ((6, 7, 0, 0, 4), (0, 7, 0, 5), (6, 5), (3, 3), (1,))
SMALL_MODULI = (0b1011, 0b1000011, 0b1000010001)
# The sparse supports, primitive pole exponents and residual degrees in the table.
PENCIL_LABELS = (
    ((2, 6, 15), (5699,), (1, 1, 1)),
    ((27, 50, 77), (2315,), (1, 2)),
    ((27, 50, 77), (2025,), (1, 2)),
    ((14, 24, 275), (853, 1203), (1, 1, 1)),
    ((14, 24, 275), (897,), (1, 1, 1)),
    ((27, 32, 302), (2509,), (1, 2)),
    ((10, 64, 297), (245,), (1, 1, 1)),
)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def read_pencils():
    table = json.loads((DATA / "degree-1229-genus-three-pencils.json").read_text())
    labels = []
    places = set()
    for row in table["pencils"]:
        taps = tuple(row["taps"])
        first, *poles = row["sections"]
        require("power" not in first, "the first section must specify the sparse zero")
        degrees = tuple(sorted(d for d, _, _ in row["residual"]))
        labels.append((taps, tuple(s["power"] for s in poles), degrees))
        places.add((taps, row["ordinate"].rstrip("0")))
    require(sorted(labels) == sorted(PENCIL_LABELS), "incorrect pencil labels or missing fibres")
    require(len(places) == len(PENCIL_LABELS), "sparse fibres with the same taps must be distinct")
    return table


def multiply(a, b, modulus):
    value = 0
    top = 1 << (modulus.bit_length()-1)
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & top:
            a ^= modulus
        b >>= 1
    return value


class PlaneField:
    def __init__(self, modulus):
        self.order = q = 1 << (modulus.bit_length()-1)
        self.mul = m = np.array([[multiply(i, j, modulus) for j in range(q)]
                                 for i in range(q)], dtype=np.int32)
        require(np.all(m[1:, 1:] != 0), "reducible small modulus")
        z = next(i for i in range(q) if m[m[i, i], i] == (i ^ 1))
        self.embed = [(i & 1) ^ (z if i & 2 else 0) ^ (int(m[z, z]) if i & 4 else 0)
                      for i in range(8)]
        self.frob = np.arange(q)
        for _ in range(3):
            self.frob = m[self.frob, self.frob]

    def eval(self, coeffs, x):
        value = 0
        for c in reversed(coeffs):
            value = self.mul[value, x] ^ self.embed[c]
        return value

    def count(self):
        q = self.order
        ys = np.arange(q)
        powers = [np.ones(q, dtype=np.int32)]
        for _ in range(4):
            powers.append(self.mul[powers[-1], ys])
        total = 0
        for x in range(q+1):
            if x == q:
                # At infinity use [1:y:0]. The point [0:1:0] misses the quartic.
                rows = [self.embed[c[4-i]] if len(c) > 4-i else 0
                        for i, c in enumerate(COLUMNS)]
            else:
                rows = [self.eval(c, x) for c in COLUMNS]
            values = np.bitwise_xor.reduce([self.mul[a, p] for a, p in zip(rows, powers)])
            total += int(np.count_nonzero(values == 0))
        return total

    def value_at(self, cols, degree, x, y):
        value = 0
        for j in range(len(cols)-1, -1, -1):
            col = cols[j]
            if x == self.order:
                c = self.embed[col[degree-j]] if len(col) > degree-j else 0
            else:
                c = self.eval(col, x)
            value = self.mul[value, y] ^ c
        return int(value)


def check_curve():
    a, b, z = symbols("a b z")
    lift = lambda c: sum(z**i for i in range(3) if c >> i & 1)
    quartic = sum(lift(v)*a**i*b**j for j, col in enumerate(COLUMNS) for i, v in enumerate(col))
    infinity = sum(lift(col[4-j])*b**j for j, col in enumerate(COLUMNS) if len(col) > 4-j)
    for equations, variables in (([quartic, quartic.diff(a), quartic.diff(b)], (a, b, z)),
                                 ([infinity, infinity.diff(b)], (b, z))):
        basis = groebner([*equations, z**3+z+1], *variables, modulus=2, order="grevlex")
        require([f.as_expr() for f in basis.polys] == [1], "smoothness certificate failed")
    fields = [PlaneField(m) for m in SMALL_MODULI]
    require([field.count() for field in fields] == [15, 83, 492], "incorrect curve counts")
    characteristic = fmpz_poly([512, 384, 216, 83, 27, 6, 1])
    # Newton sums give the traces of the first three powers of Frobenius.
    a1, a2, a3 = (int(characteristic[d]) for d in (5, 4, 3))
    traces = [-a1, a1*a1-2*a2, -a1**3+3*a1*a2-3*a3]
    require([8**j+1-s for j, s in enumerate(traces, 1)] == [15, 83, 492]
            and characteristic(1) == N and characteristic(8) == 512*N
            and characteristic.derivative()(1) % N != 0,
            "incorrect Frobenius polynomial")
    t = fmpz_poly([0, 1])
    cardinality = abs(int(characteristic.resultant(t**N-1)))
    require(cardinality.bit_length() == 11062 and
            cardinality % N**2 == 0 and gcd(cardinality//N**2, N) == 1,
            "incorrect primary order over the extension")
    require(gcd(cardinality, 8**N-1) == 1, "Jacobian order meets the residue field group order")
    return fields


def norm_polynomial(ring, cols, section):
    # Multiplication by the section on 1,Y,Y^2,Y^3 in the monic quartic algebra.
    rows = [section]
    for _ in range(3):
        row = rows[-1]
        rows.append([a+row[-1]*b for a, b in zip([ring.zero(), *row[:-1]], cols)])
    return sum((prod((row[j] for row, j in zip(rows, perm)), start=ring.one())
                for perm in permutations(range(4))), ring.zero())


def evaluate(cols, w, f):
    value = f*0
    for c in reversed(cols):
        value = (value*w+c) % f
    return value


def check():
    fields = check_curve()
    table = read_pencils()
    base = fmpz_mod_poly_ctx(2)
    small = fq_default_ctx(modulus=base([1, 1, 0, 1]), var="z")
    ring = fq_default_poly_ctx(small)
    constants = [small([i >> j & 1 for j in range(3)]) for i in range(8)]
    x = ring.gen()
    cols = [ring([constants[i] for i in col]) for col in COLUMNS]
    def section(raw):
        require(len(raw) == 4 and all(0 < len(s) <= 309-j for j, s in enumerate(raw)),
                "section exceeds degree 308")
        return [ring([constants[int(v)] for v in s]) for s in raw]

    def vanish_origin():
        # Expand at O=(0,z) using X as local parameter.
        w = ring([small.gen()])
        require(cols[1][0]+cols[3][0]*small.gen()**2 != 0, "ramified origin")
        precision = 1
        while precision < N:
            precision = min(2*precision, N)
            derivative = cols[1]+cols[3]*w.pow_trunc(2, precision)
            val = sum((c*w.pow_trunc(j, precision) for j, c in enumerate(cols)), ring.zero())
            w = (w+val*derivative.inverse_series_trunc(precision)).truncate(precision)
        def at_w(coefs):
            return sum((c*w.pow_trunc(j, N) for j, c in enumerate(coefs)), ring.zero()).truncate(N)
        require(at_w(cols).is_zero() and at_w(section(table["origin_section"])).is_zero(),
                "reference section misses the prescribed multiple of O")
    vanish_origin()
    modulus = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    g_mod = base([modulus >> i & 1 for i in range(N+1)])
    require(g_mod.degree() == N and g_mod.is_irreducible(), "incorrect certified generator model")
    origin = [[int(v) for v in s] for s in table["origin_section"]]
    for row in table["pencils"]:
        pts = row["residual"]
        require(sum(d for d, _, _ in pts) == 3, "wrong residual degree")
        # Lift all three geometric points to a common field for the collinearity test.
        # Selected residual types are 1+1+1, 1+2, or 3.
        degree = max(d for d, _, _ in pts)
        field = fields[degree-1]
        geom = []
        for d, u, v in pts:
            src = fields[d-1]
            require(0 <= u <= src.order and 0 <= v < src.order and
                    src.value_at(COLUMNS, 4, u, v) == 0, "point outside the quartic")
            if d == 1 and degree != 1:
                u = field.order if u == 8 else field.embed[u]
                v = field.embed[v]
            orbit = []
            for _ in range(d):
                orbit.append((u, v))
                u = field.order if u == field.order else int(field.frob[u])
                v = int(field.frob[v])
            require((u, v) == orbit[0], "incomplete point orbit")
            geom.extend(orbit)
        require(len(set(geom)) == 3, "residual points overlap")
        matrix = [(1, v, 0) if u == field.order else (u, v, 1) for u, v in geom]
        det = 0
        for i, j, k in permutations(range(3)):
            det ^= int(field.mul[field.mul[matrix[0][i], matrix[1][j]], matrix[2][k]])
        require(det != 0, "the residual divisor is special")
        require(any(field.value_at(origin, 308, u, v) for u, v in geom),
                "residual agrees with the reference degree-three divisor")

        taps = row["taps"]
        f = 1+x**N+sum((x**a for a in taps), ring.zero())
        f2 = base([int(i in [0, *taps, N]) for i in range(N+1)])
        require(f2.is_irreducible() and all(base.gen().pow_mod(GROUP//p, f2) != 1 for p in PRIMES),
                "incorrect sparse prime or missing known order factor")
        w = ring([constants[int(v)] for v in row["ordinate"]])
        require(w.degree() < N and not evaluate(cols, w, f),
                "recorded ordinate is not a point above the sparse coordinate")
        residual_norm = None
        for entry in row["sections"]:
            raw = entry["coefficients"]
            polys = section(raw)
            codes = [[int(v) for v in s] for s in raw]
            require(all(field.value_at(codes, 308, u, v) == 0 for u, v in geom),
                    "section misses a residual point")
            norm = norm_polynomial(ring, cols, polys).monic()
            if "power" not in entry:
                require(residual_norm is None, "sparse section must come first")
                require(not evaluate(polys, w, f),
                        "sparse section misses the recorded ordinate")
                residual_norm, remainder = divmod(norm, f)
                require(not remainder, "incorrect sparse zero fibre")
            else:
                exponent = entry["power"]
                require(residual_norm is not None and gcd(exponent, GROUP) == 1, "bad pole exponent")
                other, remainder = divmod(norm, residual_norm)
                require(not remainder and other.degree() == N and
                        all(c == 0 or c == 1 for c in other), "incorrect pole polynomial")
                binary = base([int(c == 1) for c in other])
                require(binary != f2 and binary.compose_mod(base.gen().pow_mod(exponent, g_mod), g_mod).is_zero(),
                        "pole is not the certified primitive power")
        print("Verified sparse taps", tuple(taps), "and primitive pole exponents",
              [s["power"] for s in row["sections"] if "power" in s])


if __name__ == "__main__":
    check()
