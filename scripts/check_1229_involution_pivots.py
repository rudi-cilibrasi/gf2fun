"""Verify the 75 unit pivots from projective involutions over F256 in degree 1229.

Use --known with a JSON list of the 4005 prior degree-16 labels, or import
check(known=...) with that set. The optional --matrix FILE writes all
1973 smooth orbit relations as one JSON object per line. The signed integer
columns sum to zero in logarithms modulo the full field order. They can
also be reduced modulo any divisor of that order.
"""

import argparse
from collections import Counter
import json
from pathlib import Path

from check_1229_cubic_constant_descent import field_context, map_polynomials, product_mod
from check_factor_base import DATA, polynomial


TABLE = DATA / "degree-1229-involution-pivots.json"


class Involutions:
    def __init__(self):
        field, self.ring = field_context(8, 0x11b)
        self.values = [field([(i >> j) & 1 for j in range(8)]) for i in range(256)]
        self.square = [self.encode(z*z) for z in self.values]
        self.norm_cache = {}
        self.h0, self.h1 = map_polynomials(self.ring.gen())
        self.multiply = [[self.encode(a*b) for b in self.values] for a in self.values]
        self.inverse = [0] + [self.encode(1/z) for z in self.values[1:]]
        self.trace = [int(z.trace()) for z in self.values]
        self.square_root = [self.square.index(i) for i in range(256)]

    @staticmethod
    def encode(z):
        return sum(int(t) << i for i, t in enumerate(z.to_list()))

    def matrix(self, b, c):
        a = 1 ^ self.square_root[self.multiply[b][c]]
        if self.square[a] ^ self.multiply[b][c] != 1:
            raise ArithmeticError("matrix determinant differs from one")
        return a, b, c, a

    def binary_norm(self, coefficients):
        """Return the unique binary factor and its multiplicity in the coefficient norm."""
        if coefficients in self.norm_cache:
            return self.norm_cache[coefficients]
        orbit = []
        f = self.ring.one()
        row = coefficients
        while row not in orbit:
            f *= self.ring([self.values[v] for v in row])
            orbit.append(row)
            row = tuple(self.square[v] for v in row)
        if row != coefficients or 8 % len(orbit) or any(c != 0 and c != 1 for c in f.coeffs()):
            raise ArithmeticError("coefficient conjugates do not give a binary norm")
        mask = sum((c == 1) << i for i, c in enumerate(f.coeffs()))
        norm = (mask, 8 // len(orbit))
        for row in orbit:
            self.norm_cache[row] = norm
        return norm

    def record_factors(self, factors):
        out = Counter()
        for g, e in factors:
            mask, v = self.binary_norm(tuple(map(self.encode, g.coeffs())))
            out[mask] += v*e
        return out

    def source(self, a, b, c):
        """Use relative trace u and norm v. The matrix imposes c*v+a*u+b=0."""
        out = Counter()
        def record(coefficients):
            mask, v = self.binary_norm(coefficients)
            out[mask] += v
        if b == c == 0:
            for i in range(256):
                record((i, 1))
        else:
            if c:
                record((self.square_root[self.multiply[b][self.inverse[c]]], 1))
                pairs = ((u, self.multiply[self.inverse[c]][b ^ self.multiply[a][u]])
                         for u in range(1, 256))
            else:
                pairs = ((b, v) for v in range(256))
            for u, v in pairs:
                if self.trace[self.multiply[v][self.inverse[self.square[u]]]]:
                    record((v, u, 1))
        if sum((m.bit_length()-1)*e for m, e in out.items()) != 8*(257 if c else 256):
            raise ArithmeticError("source norm has incorrect degree")
        return out

    def relation(self, matrix, independent=False):
        a, b, c, d = matrix
        av, bv, cv, dv = [self.values[i] for i in matrix]
        t = self.ring.gen()
        factors = ((cv*t+av)*self.h0+(dv*t+bv)*self.h1).factor()[1]
        if any(g.degree() > 3 for g, _ in factors):
            return None
        left = self.source(a, b, c)
        if independent:
            direct = (cv*t**257+dv*t**256+av*t+bv).factor()[1]
            if any(g.degree() > 2 or e != 1 for g, e in direct) or self.record_factors(direct) != left:
                raise ArithmeticError("source factorization disagrees with trace and norm enumeration")
        return left, self.record_factors(factors)

    def representatives(self):
        seen = set()
        for b in range(256):
            for c in range(256):
                if (b, c) in seen:
                    continue
                yield self.matrix(b, c)
                u, v = b, c
                while (u, v) not in seen:
                    seen.add((u, v))
                    u, v = self.square[u], self.square[v]


def logarithm_row(left, right):
    # N(compact)^256 = X^(2*8*256) N(source).
    row = left.copy()
    row.subtract({m: 256*e for m, e in right.items()})
    row[2] += 4096
    return {m:e for m, e in row.items() if e}


def check(known=None, matrix_path=None):
    data = json.loads(TABLE.read_text())
    pivots = data["pivots"]
    cols = {m for m, b, c in pivots}
    if (data["coefficient_modulus"] != 0x11b or len(pivots) != 75 or len(cols) != 75
            or any(m.bit_length() != 17 for m in cols)):
        raise ValueError("invalid residual pivot table")
    if known is not None:
        known = set(known)
        if (len(known) != 4005 or known & cols
                or any(m.bit_length() != 17 for m in known)):
            raise ValueError("prior degree-16 columns differ from the required complement")
        # For degree 16, the only prime divisor of the degree is 2.
        x = polynomial(2)
        for m in known | cols:
            f = polynomial(m)
            u = x.pow_mod(256, f)
            if (u+x).gcd(f).degree() or u.pow_mod(256, f) != x:
                raise ValueError(f"reducible binary column {m}")
    model = polynomial(2)*polynomial(4)**256 + polynomial(103)**256
    big = [g for g, e in model.factor()[1] if g.degree() == 1229 and e == 1]
    if len(big) != 1:
        raise ArithmeticError("degree-1229 field is not identified uniquely")
    field = big[0]
    denominator = polynomial(4).pow_mod(8*256, field)
    source = Involutions()
    for m, b, c in pivots:
        left, right = source.relation(source.matrix(b, c), independent=True)
        row = logarithm_row(left, right)
        residual = {k:row[k] for k in cols & row.keys()}
        if residual != {m: 1}:
            raise ArithmeticError(f"residual pivot differs at {m}")
        if any(k.bit_length()-1 != 16 and 24 % (k.bit_length()-1) for k in left.keys() | right.keys()):
            raise ArithmeticError("a side contains a label outside the specified base")
        if product_mod(right, field).pow_mod(256, field) != denominator*product_mod(left, field) % field:
            raise ArithmeticError(f"unprojected field identity failed at {m}")
    print("All 75 unprojected identities and the integer 75-by-75 identity submatrix passed.", flush=True)
    if matrix_path is not None:
        count = total = 0
        with Path(matrix_path).open("w") as out:
            for matrix in source.representatives():
                total += 1
                relation = source.relation(matrix)
                if relation is not None:
                    row = logarithm_row(*relation)
                    degrees = {m:e for m, e in row.items() if m.bit_length() == 17}
                    base = {m:e for m, e in row.items() if m.bit_length() != 17}
                    out.write(json.dumps({"H":matrix,"degree16":degrees,"base":base},separators=(",",":"))+"\n")
                    count += 1
        if (total, count) != (8230, 1973):
            raise ArithmeticError(f"unexpected orbit or smooth-row count: {total}, {count}")
        print(f"Wrote {count} complete norm relations from {total} binary Frobenius orbits.")
    return cols


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--known", type=Path, help="JSON list of the preceding 4005 labels")
    parser.add_argument("--matrix", type=Path, help="write all smooth involution norm relations")
    args = parser.parse_args()
    check(json.loads(args.known.read_text()) if args.known else None, args.matrix)
