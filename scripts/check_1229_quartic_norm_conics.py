"""Enumerate conic quotients of norm X on the specified plane quartic over F8.

Pass --list to print the 59 functions of degree at most five. The six digits
in each form are the coefficients of 1, X, X², Y, XY, Y² in that order.
Requires python-flint, numpy and sympy.
"""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, product

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_genus_three_functions import multiply
from check_1229_genus_three_pencils import COLUMNS, DATA, norm_polynomial, require


class Conics:
    def __init__(self):
        small = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 1, 0, 1]), var="z")
        self.k = [small([i >> j & 1 for j in range(3)]) for i in range(8)]
        self.index = {value: i for i, value in enumerate(self.k)}
        self.ring = fq_default_poly_ctx(small)
        self.x = self.ring.gen()
        self.lines = [self.x+c for c in self.k]+[self.ring.one()]
        self.curve = [self.ring([self.k[i] for i in col]) for col in COLUMNS]

    def section(self, coefficients):
        a = [self.k[i] for i in coefficients]
        return [self.ring(a[:3]), self.ring(a[3:5]), self.ring(a[5:]), self.ring.zero()]

    def norm(self, section):
        return norm_polynomial(self.ring, self.curve, section)

    def code(self, p):
        return tuple(self.index[c] for c in p)

    def projective_norms(self):
        # Normalize the last nonzero coefficient to one, including degenerate conics.
        classes = defaultdict(list)
        for i in range(6):
            for prefix in product(range(8), repeat=i):
                a = prefix+(1,)+(0,)*(5-i)
                norm = self.norm(self.section(a))
                require(not norm.is_zero() and norm.degree() <= 8, "incorrect conic norm degree")
                classes[self.code(norm.monic())].append((a, norm.leading_coefficient()))
        return classes

    def equation(self, a, b, s=0, t=8):
        # Encode the T-degree j block of N(A+TB) at powers X^(9j+i).
        # Each coefficient has X-degree <= 8. Bezout, or the weighted
        # degrees in the determinant, also gives this bound in each block.
        packed = self.norm([u+self.x**9*v for u, v in zip(a, b)])
        require(packed.degree() < 45, "determinant exceeded its bidegree")
        cols = [self.ring([packed[9*j+i] for i in range(9)]) for j in range(5)]
        require(cols[0]*self.lines[t] == cols[4]*self.lines[s] and cols[4] == self.norm(b),
                "incorrect normalized conic norm")
        # A second determinant evaluation directly tests the block packing.
        at = self.k[2]
        require(sum((c*at**j for j, c in enumerate(cols)), self.ring.zero()) ==
                self.norm([u+at*v for u, v in zip(a, b)]), "incorrect bivariate equation")
        content = cols[4]
        for c in cols:
            content = content.gcd(c)
        cols = [c//content for c in cols]
        scale = cols[4].leading_coefficient()
        return [c/scale for c in cols]

    def census(self, norms):
        require(sum(map(len, norms.values())) == 37449 and len(norms) == 37066,
                "incorrect projective conic or norm count")
        by_equation = defaultdict(list)
        pair_degrees = Counter()
        for key, denominators in norms.items():
            for a, la in norms.get((0,)+key, ()):
                for b, lb in denominators:
                    # The inverse of the fourth-power map on F8 is squaring.
                    scale = (lb/la)**2
                    numerator = tuple(self.index[self.k[i]*scale] for i in a)
                    A, B = self.section(numerator), self.section(b)
                    eq = self.equation(A, B)
                    d = max(c.degree() for c in eq)
                    pair_degrees[d] += 1
                    bucket = by_equation[tuple(self.code(c) for c in eq)]
                    # Different elements of the field can have the same minimal polynomial.
                    for item in bucket:
                        if multiply(A, item["B"], self.curve) == multiply(B, item["A"], self.curve):
                            item["pairs"].append((numerator, b))
                            break
                    else:
                        bucket.append(dict(A=A, B=B, degree=d, equation=eq, pairs=[(numerator, b)]))
        return pair_degrees, [r for rows in by_equation.values() for r in rows]

    def homogeneous_value(self, coeffs, s, t):
        d = len(coeffs)-1
        return sum((v*s**i*t**(d-i) for i, v in enumerate(coeffs)), self.ring.zero())

    def reverse(self, coeffs):
        degree = max(w.degree() for w in coeffs)
        return [self.ring([w[i] for w in coeffs]) for i in range(degree+1)]

    def projective_pairs(self, norms):
        # Put N(A)/L_s and N(B)/L_t in the same monic bucket.
        classes = defaultdict(lambda: defaultdict(list))
        for encoded, forms in norms.items():
            norm = self.ring([self.k[c] for c in encoded])
            classes[encoded][8].extend(forms)
            for s, c in enumerate(self.k):
                if norm(c).is_zero():
                    classes[self.code(norm//self.lines[s])][s].extend(forms)
        count = 0
        degrees = Counter()
        mutual = []
        for by_root in classes.values():
            for s, t in combinations(sorted(by_root), 2):
                for (a, la), (b, lb) in product(by_root[s], by_root[t]):
                    count += 1
                    scale = (lb/la)**2
                    top = tuple(self.index[self.k[i]*scale] for i in a)
                    eq = self.equation(self.section(top), self.section(b), s, t)
                    d = max(p.degree() for p in eq)
                    if d > 5:
                        continue
                    degrees[d] += 1
                    tr = self.reverse(eq)
                    ns = self.homogeneous_value(tr, self.k[s], self.k[1])
                    nt = tr[-1] if t == 8 else self.homogeneous_value(tr, self.k[t], self.k[1])
                    # Reverse norm of L_s/L_t must be a constant times U.
                    kappa = ns.leading_coefficient()/nt.leading_coefficient()
                    if ns != kappa*self.x*nt:
                        continue
                    # Scaling the first coordinate by alpha and the second by
                    # beta requires beta^4=alpha and beta=kappa*alpha^d.
                    for alpha in self.k[1:]:
                        beta = kappa*alpha**d
                        if beta**4 == alpha:
                            mutual.append([d, s, t, self.index[alpha], self.index[beta], *encode((top, b))])
        require(count == 5811 and degrees == {3:584, 4:1671, 5:1089},
                "incorrect projective norm pair counts")
        return sorted(mutual)


def key(pair):
    a, b = pair
    return sum(c != 0 for c in a+b), sum(c != 0 for c in b), a, b


def encode(pair):
    return ["".join(map(str, f)) for f in pair]


def check(listing=False):
    curve = Conics()
    norms = curve.projective_norms()
    pairs, functions = curve.census(norms)
    require(pairs == {4: 63, 5: 52, 6: 48, 7: 49, 8: 29}, "incorrect presentation degrees")
    degrees = Counter(row["degree"] for row in functions)
    require(degrees == {4: 7, 5: 52, 6: 48, 7: 49, 8: 29} and
            all(len(row["pairs"]) == (9 if row["degree"] == 4 else 1) for row in functions),
            "incorrect distinct functions or representation multiplicities")
    table = defaultdict(list)
    reverse_degrees = Counter()
    reverse_linear = []
    for row in functions:
        d, eq = row["degree"], row["equation"]
        if d > 5:
            continue
        name = encode(min(row["pairs"], key=key))
        table[str(d)].append(name)
        rev = curve.reverse(eq)
        common = rev[0].gcd(rev[-1])
        a, b = rev[0]//common, rev[-1]//common
        s = b.leading_coefficient()
        a, b = a/s, b/s
        backward = max(a.degree(), b.degree())
        reverse_degrees[d, backward] += 1
        if backward == 1:
            reverse_linear.append([d, name, list(curve.code(a)), list(curve.code(b))])
        values = [curve.homogeneous_value(eq, s, curve.k[1]) for s in curve.k]+[eq[-1]]
        for i, j in combinations(range(9), 2):
            common = values[i].gcd(values[j])
            degree = max(values[i].degree(), values[j].degree())-common.degree()
            require((degree <= 1) == ((i, j) == (0, 8)), "unexpected linear fractional forward norm")
    for rows in table.values():
        rows.sort()
    receipt = json.loads((DATA/"degree-1229-quartic-norm-conics.json").read_text())
    require(dict(table) == receipt["functions"] and sorted(reverse_linear) == receipt["reverse_linear"],
            "incorrect norm functions or reverse-linear models")
    mutual = curve.projective_pairs(norms)
    require(mutual == receipt["mutual_pairs"] and len(mutual) == 6 and
            all(row[0] == 5 for row in mutual) and len({tuple(row[1:3]) for row in mutual}) == 6,
            "incorrect mutual norm pairs")
    require(reverse_degrees == {(4,1):1, (4,3):3, (4,4):3, (5,1):1, (5,2):2, (5,3):26, (5,4):23},
            "incorrect reverse norm degrees")
    for d in (4, 5):
        print("Degree", d, "has", len(table[str(d)]), "distinct norm-X functions")
        if listing:
            for a, b in table[str(d)]:
                print(a, b)
    print("Reverse-linear functions", sorted(reverse_linear))
    print("Mutual projective pairs, up to simultaneous inversion", mutual)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print the numerator and denominator of every function")
    check(parser.parse_args().list)
