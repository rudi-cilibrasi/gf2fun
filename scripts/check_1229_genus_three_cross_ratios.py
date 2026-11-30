"""Reconstruct the genus-three norm ratios and check the joint sparse-root index bounds.

Run with python-flint, numpy and sympy. Coordinates in the two checksums are
unsigned masks padded to 160 little-endian bytes, in the pencil receipt's order.
"""
import hashlib
import json
from itertools import combinations
from math import gcd, prod

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_genus_three_functions import multiply, quotient
from check_1229_genus_three_pencils import COLUMNS, DATA, evaluate, read_pencils, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


def digest(values):
    return hashlib.sha256(b"".join(mask_of(z).to_bytes(160, "little") for z in values)).hexdigest()


def binary_inverse(value, field):
    d, inverse, _ = value.xgcd(field)
    require(d == 1, "nonunit binary denominator")
    return inverse


def ordinate_of_pole(curve, section, field):
    """GCD in Y over the field F8[g], represented by coefficients modulo field."""
    a, b = curve[:], section[:]
    for v in (a, b):
        while v and not v[-1]:
            v.pop()
    while b:
        inverse = b[-1].inverse_mod(field)
        while len(a) >= len(b):
            offset = len(a)-len(b)
            scalar = a[-1]*inverse % field
            for j, c in enumerate(b):
                a[offset+j] -= scalar*c % field
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    require(len(a) == 2, "pole section must select precisely one ordinate")
    w = a[0]*a[1].inverse_mod(field) % field
    require(not evaluate(curve, w, field) and not evaluate(section, w, field),
            "incorrect primitive pole ordinate")
    return w


class CoordinateFunctions:
    def __init__(self, modulus, raw):
        base = fmpz_mod_poly_ctx(2)
        small = fq_default_ctx(modulus=base([1, 1, 0, 1]), var="z")
        self.ring = fq_default_poly_ctx(small)
        self.constants = [small([(i >> j) & 1 for j in range(3)]) for i in range(8)]
        self.conjugates = {a: (a**2, a**4) for a in self.constants}
        self.field = self.binary(modulus)
        self.curve = self.decode(COLUMNS)
        source = [self.decode(raw["zero_2"]), self.decode(raw["zero_5"])]
        pole = [self.decode(raw["infinity_3"]), self.decode(raw["infinity_4"])]
        cubic = self.decode(raw["cubic"])
        xn = self.ring.gen()**N
        source.append(quotient(self.ring, self.curve, [p*xn for p in cubic],
                               multiply(*source, self.curve)))
        pole.append(quotient(self.ring, self.curve, cubic, multiply(*pole, self.curve)))
        self.functions = list(zip(source, pole))

    def binary(self, mask):
        return self.ring([self.constants[mask >> j & 1] for j in range(mask.bit_length())])

    def decode(self, cols):
        return [self.ring([self.constants[int(a)] for a in c]) for c in cols]

    def specialize(self, cols, x):
        return [p.compose_mod(x, self.field) for p in cols]

    def norms(self, x, w):
        out = []
        for numerator, denominator in self.functions:
            top = evaluate(self.specialize(numerator, x), w, self.field)
            bottom = evaluate(self.specialize(denominator, x), w, self.field)
            z = top*bottom.inverse_mod(self.field) % self.field
            z2 = self.ring([self.conjugates[c][0] for c in z])
            z4 = self.ring([self.conjugates[c][1] for c in z])
            norm = z*z2*z4 % self.field
            require(all(c == 0 or c == 1 for c in norm), "nonbinary coefficient norm")
            out.append(polynomial(sum((c == 1) << j for j, c in enumerate(norm))))
        return out


def check_offsets(r, g, field, families, expected_size):
    z = [1 << t for t in range(1, N)]
    inv = [pow(1-u, -1, GROUP) for u in z]
    previous = [0]  # Include the sparse root itself.
    for e, f in families:
        require(gcd(N*(e-f), GROUP) == 1, "offset family has a nonunit determinant")
        # The roots of (T+e)^N-(T+f)^N modulo p|C are precisely the N-1 offsets.
        # A single product-gcd checks separation from every preceding family and zero.
        product = 1
        for c in previous:
            difference = pow(c+e, N, COFACTOR)-pow(c+f, N, COFACTOR)
            product = product*difference % COFACTOR
        require(gcd(product, COFACTOR) == 1, "overlapping offsets at a cofactor prime")
        previous.extend((f*u-e)*v % COFACTOR for u, v in zip(z, inv))

        # Raising the normalized value to 1-2^t gives (r/g^e)(g^f/r)^(2^t).
        for p in PRIMES:
            root = r.pow_mod(GROUP//p, field)
            generator = g.pow_mod(GROUP//p, field)
            require(root != 1, "the sparse root misses a known prime")
            a = root*generator.pow_mod(-e % p, field) % field
            b = generator.pow_mod(f % p, field)*binary_inverse(root, field) % field
            for _ in range(1, N):
                b = b*b % field
                require(a*b % field != 1, "normalized root misses a known prime")
    require(len(previous) == expected_size, "incorrect joint family size")
    print("Verified", expected_size, "joint normalized values including the sparse root")


def check():
    receipt = json.loads((DATA/"degree-1229-genus-three-cross-ratios.json").read_text())
    original = read_pencils()
    modulus = int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    native = CoordinateFunctions(modulus, original["coordinate_sections"])
    field, g = polynomial(modulus), polynomial(2)
    roots = {tuple(row["taps"]): (polynomial(int(row["root_hex"], 16)), row["family_size"])
             for row in receipt["root_coordinates"]}
    require(len(roots) == 5 and set(roots) == {tuple(r["taps"]) for r in original["pencils"]},
            "incorrect sparse-root labels")
    groups = {t: [] for t in roots}
    all_poles = []
    one = polynomial(1)
    for row in original["pencils"]:
        taps = tuple(row["taps"])
        r, _ = roots[taps]
        require(1+sum((r.pow_mod(i, field) for i in (*taps, N)), one*0) == 0,
                "incorrect embedding of a sparse root")
        x = native.binary(mask_of(r))
        w = native.decode([row["ordinate"]])[0].compose_mod(x, native.field)
        require(not evaluate(native.specialize(native.curve, x), w, native.field) and
                not evaluate(native.specialize(native.decode(row["sections"][0]["coefficients"]), x), w, native.field),
                "sparse ordinate misses the named fibre")
        sparse = native.norms(x, w)
        archived = [polynomial(int(v, 16)).compose_mod(r, field) for v in row["norm_hex"]]
        require(sparse == archived and prod(sparse, start=one) % field == r.pow_mod(3*N, field),
                "sparse norms disagree with the original receipt")
        poles = {}
        for s in row["sections"][1:]:
            e = s["power"]
            x = native.ring.gen().pow_mod(e, native.field)
            w = ordinate_of_pole(native.specialize(native.curve, x),
                                 native.specialize(native.decode(s["coefficients"]), x), native.field)
            poles[e] = native.norms(x, w)
            all_poles.extend(poles[e])
            require(prod(poles[e], start=one) % field == g.pow_mod(3*N*e, field),
                    "incorrect measured primitive product")
        groups[taps].append((sparse, poles))
    require(len(all_poles) == 24 and digest(all_poles) == receipt["pole_norms_sha256"],
            "incorrect primitive norm coordinates")

    all_ratios = []
    for taps, rows in groups.items():
        r, expected_size = roots[taps]
        families = [(e, 0) for _, poles in rows for e in poles]
        for (a, qs), (b, qt) in combinations(rows, 2):
            for e, at_e in qs.items():
                for f, at_f in qt.items():
                    ratios = [ai*fi*binary_inverse(bi*ei % field, field) % field
                              for ai, bi, ei, fi in zip(a, b, at_e, at_f)]
                    power = 3*N*(f-e)
                    require(gcd(power, GROUP) == 1 and
                            prod(ratios, start=one) % field == g.pow_mod(power % GROUP, field),
                            "the cross-ratio product is not the certified primitive power")
                    require(all(z.pow_mod(KNOWN, field) != 1 and
                                all(z.pow_mod(GROUP//p, field) != 1 for p in PRIMES) for z in ratios),
                            "missing order component in a measured cross-ratio")
                    all_ratios.extend(ratios)
                    families.append((e, f))
        check_offsets(r, g, field, families, expected_size)
    require(len(all_ratios) == 9 and digest(all_ratios) == receipt["cross_ratios_sha256"],
            "incorrect cross-ratio coordinates")
    require(KNOWN**3*COFACTOR > 1 << 1800, "incorrect individual order lower bound")
    print("Verified all seven sparse fibres, eight primitive poles and three primitive cross-ratio products.")


if __name__ == "__main__":
    check()
