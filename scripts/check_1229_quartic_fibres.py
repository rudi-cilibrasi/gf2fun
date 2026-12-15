"""Verify primitive fibres and degree-1229 functions on the class-number-seven quartic."""
import json
from math import gcd
from pathlib import Path

from check_1229_grid24 import require
from check_1229_quartic_ray import N, ROWS
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial


def monomials(p, q):
    """A basis of L(pB+qC) for the bounds used here."""
    yield 0, 0
    for n in range(3, p+1):
        if n == 4:
            continue
        a, b = {0: (0, 0), 1: (3, -1), 2: (1, 1)}[n % 3]
        yield a+(n-3*a-2*b)//3, b
    for n in range(3, q+1):
        if n == 4:
            continue
        a, b = {0: (0, 0), 1: (-3, 1), 2: (-2, 1)}[n % 3]
        m = (n+2*a-b)//3
        yield a-m, b+m
    if p and q:
        yield -1, 2
        yield 0, 1
        yield 0, 2


def powers(x, field):
    inv = x.xgcd(field)[1]
    require((x*inv) % field == 1, "zero coordinate")
    table = {0: polynomial(1)}
    for i in range(1, 420):
        table[i] = table[i-1]*x % field
        table[-i] = table[1-i]*inv % field
    return table


def bounds(k):
    return {0: 0, 4: N, 5: 418}.get(k, 14+k)


def verify_point(field, z, point):
    x = polynomial(int(point["x"], 16))
    require(0 <= x.degree() < N, "bad x coordinate")
    y = x**3*(1+z)*(1+x+x*x).xgcd(field)[1] % field
    require((x**3+y+x*y+x*x*y+x*y**3) % field == 0 and (z*x*x+y**3) % field == 0,
            "point outside fibre")
    k = point["class"]
    require(0 <= k < 7, "bad class")
    p = bounds(k)
    q = N-p
    cols = list(monomials(p, q))
    require(len(cols) == N-2 and p % 7 == k, "basis dimensions")
    bits = int(point["combination"], 16)
    require(0 < bits < 1 << len(cols), "invalid vector")
    X, Y = powers(x, field), powers(y, field)
    total = polynomial(0)
    for j, (a, b) in enumerate(cols):
        require(a+3*b >= 0 and 3*a+2*b <= p and b-2*a <= q, "pole bound")
        if bits >> j & 1:
            total += X[a]*Y[b]
    require(total % field == 0, "section does not vanish")
    return k


def verify_fibre(field, fibre):
    e = fibre["exponent"]
    require(gcd(e, GROUP) == 1, "nonprimitive power")
    z = polynomial(2).pow_mod(e, field)
    points = fibre["points"]
    require(len({int(row["x"], 16) for row in points}) == len(points) == 7,
            "incomplete fibre")
    classes = sorted(verify_point(field, z, point) for point in points)
    require(sum(classes) % 7 == 0, "class sum")
    print("Fibre", e, "classes", classes)
    return set(classes)


def main():
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    g = polynomial(2)
    t = g.pow_mod(1024, field)
    require(field.degree() == N and irreducible(field) and
            (t**5+t**2+1+g*(t**3+t)) % field == 0, "wrong primitive coordinate")
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-quartic-fibres.json"
    fibres = json.loads(path.read_text())
    classes = [verify_fibre(field, fibre) for fibre in fibres]
    require([(row["exponent"], sorted(pt["class"] for pt in row["points"])) for row in fibres]
            == [(121499, list(range(7))), (7989, [0, 3, 4, 4, 5, 6, 6])], "class table")
    require(sum(bounds(k) for k in classes[0]) == 7*245, "joint pole divisor")
    needed = set()
    for taps, (_, u, v) in ROWS.items():
        p, q = max(0, 3*v-2*u), max(0, -2*v-u)
        require(p+q == N and p == bounds(p % 7) and gcd(3*v-2*u, GROUP) == 1,
                "sparse pole divisor")
        needed.add(p % 7)
        for row in fibres:
            power = row["exponent"]*pow(3*v-2*u, -1, GROUP) % GROUP
            root = g.pow_mod(power, field)
            value = sum(root.pow_mod(i, field) for i in (*taps, N)) + 1
            require(value != 0, "sparse and primitive places coincide")
    require(all(needed <= s for s in classes), "sparse classes do not share a fibre")


if __name__ == "__main__":
    main()
