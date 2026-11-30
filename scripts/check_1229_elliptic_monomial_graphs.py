"""Five-term graphs of binary elliptic endomorphisms specialized in degree 1229.

Run with python-flint, NumPy and SymPy. The archive uses the canonical
sparse orientation. A pair of masks k,l means (k0+k1*T)/(l0+l1*T).
Each index is relative to the product of the prime powers in curve_orders.
On the ordinary curves only that component of the index is known.
"""

import argparse
import json
import subprocess
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod

from check_1229_frobenius_height import read_supports
from check_1229_quadratic_elliptic_cardinalities import (
    SMALL_E0,
    SMALL_E1,
    cardinalities,
)
from check_degree_1229 import GROUP, KNOWN, PRIMES, N
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import R, X, mask_of, mask_polynomial, require
from flint import fmpz, fq_default_ctx

ONE = R.one()
MAPS = tuple(permutations((1, 2, 3), 2))
RECORD = DATA / "degree-1229-elliptic-monomial-graphs.json"
Q = GROUP + 2


def reduce_fraction(num, den):
    common = num.gcd(den)
    return num // common, den // common


def differential(left, right, difference, trace):
    """Return x(P+Q) from the abscissae of P,Q,P-Q in F2(X)."""
    u, v = left
    s, t = right
    g, h = difference
    cross = (u * t + v * s) ** 2
    correction = (u * t) * (v * s) if trace == -1 else (v * t) ** 2
    return reduce_fraction(g * cross + h * correction, h * cross)


def double_rational(point, trace):
    u, v = point
    if trace == -1:
        return (u + v) ** 4, (u * v) ** 2
    if trace == -2:
        return (u + v) ** 4, v**4
    return u**4, v**4


@cache
def multiple(a, trace):
    if a == 1:
        return X, ONE
    if a % 2 == 0:
        return double_rational(multiple(a // 2, trace), trace)
    return differential(multiple(a // 2, trace), multiple(a // 2 + 1, trace), (X, ONE), trace)


@cache
def abscissa(a, b, trace):
    """x((a+b*pi)P) in the representative with the given binary trace."""
    if b == 0:
        return multiple(a, trace)
    if a == 0:
        return tuple(p**2 for p in multiple(abs(b), trace))
    if a == 1 and abs(b) == 1:
        if trace == 0:
            plus = X**3 + X**2 + X, (X + 1) ** 2
            minus = X**3 + X**2 + 1, X**2
        elif trace == -1:
            plus = X**2 + 1, X
            minus = reduce_fraction((X**2 + 1) * (X + 1) ** 2 + X**2, X * (X + 1) ** 2)
        else:
            plus = X + 1, ONE
            minus = reduce_fraction((X + 1) * (X + X**2) ** 2 + 1, (X + X**2) ** 2)
        return plus if b > 0 else minus
    if a > 1:
        return differential(abscissa(a - 1, b, trace), (X, ONE), abscissa(a - 2, b, trace), trace)
    sign = 1 if b > 0 else -1
    return differential(abscissa(1, b - sign, trace), (X**2, ONE), abscissa(1, b - 2 * sign, trace), trace)


def projective_images(p, d):
    """Binary forms p of homogeneous degree d in the six input coordinates."""
    reverse = p.reverse(d)
    shift = p.compose(X + 1)
    reverse_shift = reverse.compose(X + 1)
    return {
        (2, 1): mask_of(p),
        (1, 2): mask_of(reverse),
        (3, 1): mask_of(shift),
        (3, 2): mask_of(shift.reverse(d)),
        (1, 3): mask_of(reverse_shift),
        (2, 3): mask_of(reverse_shift.reverse(d)),
    }


def exponents(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph_shapes(num, den, degree):
    nums, dens = projective_images(num, degree), projective_images(den, degree)
    minimum = 2 * (degree + 1)
    shapes = []
    for source in MAPS:
        a, b = nums[source], dens[source]
        for target in MAPS:
            m, p = target
            const = (a if p & 1 else 0) ^ (b if m & 1 else 0)
            linear = (a if p & 2 else 0) ^ (b if m & 2 else 0)
            weight = const.bit_count() + linear.bit_count()
            minimum = min(minimum, weight)
            if weight == 5:
                shape = tuple((i, 0) for i in exponents(const)) + tuple((i, 1) for i in exponents(linear))
                shapes.append((shape, source, target))
    return minimum, shapes


def translate_shapes():
    """Clear the denominators in x²z²+x+z=0 after two projective changes."""
    for source in MAPS:
        for target in MAPS:
            a, b, c, d = (mask_polynomial(m) for m in (*source, *target))
            shape = set()
            for f, g in ((a * a, c * c), (a * b, d * d), (b * b, c * d)):
                for i in exponents(mask_of(f)):
                    for j in exponents(mask_of(g)):
                        shape.symmetric_difference_update(((i, j),))
            if len(shape) == 5:
                yield tuple(sorted(shape)), source, target


@cache
def specialize(shape):
    """Enumerate possible endpoint differences and retain precisely five distinct positions."""
    dx, dy = (max(pt[i] for pt in shape) for i in (0, 1))
    differences = [(i - k, j - l) for (i, j), (k, l) in combinations(shape, 2)]
    require(any(a * d != b * c for (a, b), (c, d) in combinations(differences, 2)), "collinear graph")
    results = []
    for u in range(1, 2 * N * dy + 1):
        choices = set()
        for a, b in differences:
            if b:
                for width in (N, -N):
                    if (width - a * u) % b == 0:
                        choices.add((width - a * u) // b)
            elif abs(a * u) == N:
                choices.update(range(2 * N * dx + 1))
        for v in choices:
            if v < 0 or gcd(u, v) != 1:
                continue
            es = sorted({i * u + j * v for i, j in shape})
            if len(es) == 5 and es[-1] - es[0] == N:
                taps = tuple(i - es[0] for i in es[1:4])
                reciprocal = tuple(N - i for i in reversed(taps))
                results.append((min(taps, reciprocal), taps > reciprocal, u, v))
    return results


def binary_curve_classes():
    """Quotient all nonsingular binary Weierstrass models by integral coordinate changes."""
    remaining = set()
    for a1, a2, a3, a4, a6 in product(range(2), repeat=5):
        b8 = a1 * a6 ^ a1 * a3 * a4 ^ a2 * a3 ^ a4
        if a1 * b8 ^ a3 ^ a1 * a3:
            remaining.add((a1, a2, a3, a4, a6))
    representatives = [(0, 0, 1, 0, 0), (0, 0, 1, 1, 0), (0, 0, 1, 1, 1), (1, 0, 0, 0, 1), (1, 1, 0, 0, 1)]
    traces = []
    for a1, a2, a3, a4, a6 in representatives:
        orbit = set()
        for r, s, t in product(range(2), repeat=3):
            orbit.add(
                (
                    a1,
                    a2 ^ r ^ s ^ (a1 * s),
                    a3 ^ (a1 * r),
                    a4 ^ r ^ (a1 * t) ^ (a1 * r * s) ^ (a3 * s),
                    a6 ^ r ^ (a2 * r) ^ (a4 * r) ^ t ^ (a1 * r * t) ^ (a3 * t),
                )
            )
        require(orbit <= remaining, "isomorphic representatives or singular orbit")
        remaining -= orbit
        affine = sum(
            (y ^ a1 * x * y ^ a3 * y) == (x ^ a2 * x ^ a4 * x ^ a6) for x, y in product(range(2), repeat=2)
        )
        traces.append(2 - affine)
    require(not remaining and traces == [0, -2, 2, -1, 1], "incomplete binary elliptic curves")


def collect():
    atlas = set(read_supports())
    rows, supports = set(), defaultdict(set)
    profiles = Counter()
    light = []

    def add(model, shapes):
        for shape, source, target in shapes:
            for taps, reverse, u, v in specialize(tuple(sorted(shape))):
                supports[model].add(taps)
                if taps not in atlas:
                    continue
                # Substitute r^{-1} in the two projectivities, clearing their monomial denominators.
                coordinates = (*source, *target)
                if reverse:
                    coordinates = tuple({1: 2, 2: 1, 3: 3}[t] for t in coordinates)
                rows.add((model, taps, u, v, coordinates))

    bound = N + 2
    for trace in (0, -1, -2):
        # 4 deg(a+b*pi)=(2a+trace*b)^2+(8-trace^2)b^2.
        limit = isqrt((4 * bound) // (8 - trace**2))
        for b in range(-limit, limit + 1):
            width = isqrt(4 * bound - (8 - trace**2) * b * b)
            for a in range(1, (width - trace * b) // 2 + 1, 2):
                degree = a * a + trace * a * b + 2 * b * b
                if degree > bound:
                    continue
                num, den = abscissa(a, b, trace)
                require(max(num.degree(), den.degree()) == degree, "endomorphism degree mismatch")
                minimum, shapes = graph_shapes(num, den, degree)
                profiles[trace, minimum] += 1
                if minimum <= 5:
                    light.append((trace, a, b, degree, minimum))
                add(f"{trace},{a},{b}", shapes)
    graph_union = set().union(*supports.values())
    add("translate", translate_shapes())
    return (
        sorted(rows),
        {k: len(v) for k, v in supports.items()},
        sorted(profiles.items()),
        light,
        len(graph_union),
    )


def mob(t, k, l):
    forms = (None, t**0, t, t + 1)
    return forms[k] / forms[l]


def ladder(x, m, trace=0):
    """Projective differential ladder, including the point at infinity."""
    m = abs(m)
    if m == 0:
        return x**0, x * 0

    def double(point):
        u, v = point
        if trace == -1:
            return (u + v).square().square(), (u * v).square()
        if trace == -2:
            u += v
        return u.square().square(), v.square().square()

    lo = (x, x**0)
    hi = double(lo)
    for bit in bin(m)[3:]:
        u, v = lo
        s, t = hi
        us, sv = u * t, v * s
        den = (us + sv).square()
        correction = us * sv if trace == -1 else (v * t).square()
        mid = (x * den + correction, den)
        dbl = double(lo if bit == "0" else hi)
        lo, hi = (dbl, mid) if bit == "0" else (mid, dbl)
    require(not (lo[0].is_zero() and lo[1].is_zero()), "invalid point")
    return lo


def curve_orders():
    primes = json.loads((DATA / "degree-2458-projective-orders.json").read_text())["relative_primes"]
    ordinary, ss = cardinalities()
    ss_primes = [*SMALL_E1, ss // prod(SMALL_E1)]
    require(
        len(set(primes)) == len(primes) and prod(primes) == Q and prod(ss_primes) == ss,
        "incorrect supersingular cardinality",
    )
    factorizations = {
        (0, 0): (Q, primes),
        (0, 1): (Q, primes),
        (-1, 0): (ordinary, SMALL_E0),
        (-1, 1): (2 * Q - ordinary, (2, 2459, 36871, 36871)),
        (-2, 0): (ss, ss_primes),
    }
    for total, primes in factorizations.values():
        require(
            total % prod(primes) == 0
            and gcd(total // prod(primes), prod(primes)) == 1
            and all(fmpz(p).is_prime() for p in set(primes)),
            "invalid prime components",
        )
    return factorizations


def evaluate(polynomial, x):
    value = 0 * x
    for coefficient in reversed(list(polynomial)):
        value = value * x + int(coefficient)
    return value


def certify(rows):
    groups = defaultdict(list)
    for model, taps, u, v, coordinates in rows:
        groups[taps].append((model, u, v, coordinates))
    out = []
    orders = curve_orders()
    for taps, items in groups.items():
        f = ONE + X**N + sum(X**j for j in taps)
        require(f.is_irreducible(), "reducible sparse field")
        field = fq_default_ctx(modulus=f, fq_type="FQ_NMOD")
        r = field.gen()
        require(r**KNOWN != 1 and all(r ** (GROUP // p) != 1 for p in PRIMES), "sparse order check failed")

        @cache
        def order(x, trace, twist):
            total, primes = orders[trace, twist]
            require(ladder(x, total, trace)[1].is_zero(), "elliptic cardinality failed")
            bound, index = total, 1
            for p in sorted(primes):
                if bound % p == 0 and ladder(x, bound // p, trace)[1].is_zero():
                    bound //= p
                    index *= p
            if total != prod(primes):
                require(not ladder(x, prod(primes), trace)[1].is_zero(), "missing ordinary residual")
            return index

        for model, u, v, (k, l, m, p) in items:
            x, y = mob(r**u, k, l), mob(r**v, m, p)
            if model == "translate":
                trace = twist = 0
                require((x**3).trace() == 0 and (x * y) ** 2 == x + y, "incorrect torsion translation")
                third = 1 / (x * y)
                require(
                    (x * third) ** 2 == x + third and (y * third) ** 2 == y + third,
                    "invalid third abscissa",
                )
                indices = [order(z, trace, twist) for z in (x, y, third)]
            else:
                trace, a, b = map(int, model.split(","))
                if trace == -1:
                    twist = int((x + 1 / x**2).trace())
                else:
                    twist = int((x**3 + (x if trace == -2 else 0)).trace())
                num, den = abscissa(a, b, trace)

                require(evaluate(num, x) == y * evaluate(den, x), "incorrect specialized isogeny")
                ix, iy = order(x, trace, twist), order(y, trace, twist)
                if trace == 0:
                    eigen = (1 if twist else -1) * (1 << ((N + 1) // 2))
                    scalar = (a + b * eigen) % Q
                    z, w = ladder(x, scalar)
                    require(
                        not w.is_zero() and z == w * y and iy == ix * gcd(scalar, Q // ix),
                        "incorrect Frobenius scalar on trace-zero curve",
                    )
                if trace == -1:
                    degree = a * a - a * b + 2 * b * b
                    z, w = ladder(x, degree, trace)
                    require(z == w * y**degree, "ordinary duplication identity failed")
                indices = [ix, iy]
            out.append(
                {
                    "model": model,
                    "taps": taps,
                    "u": u,
                    "v": v,
                    "coordinates": (k, l, m, p),
                    "twist": twist,
                    "indices": indices,
                }
            )
    return out


def quintic_fibre():
    f = X**N + X**878 + X**644 + X**234 + 1
    field = fq_default_ctx(modulus=f, fq_type="FQ_NMOD")
    r = field.gen()
    x = r ** (-117)
    rhs = x**3 + x
    y = rhs
    for _ in range((N - 1) // 2):
        y = y.square().square() + rhs
    require(y * y + y == rhs, "point outside the quintic curve")
    values = [x]
    for u, v in product(range(2), repeat=2):
        slope = (y + v) / (x + u)
        values.append(slope.square() + x + u)
    target = r ** (-761)
    require(
        len(set(values)) == 5 and all(z**5 + target * z**4 + z**3 + target * z**2 + 1 == 0 for z in values),
        "quintic does not split over the sparse field",
    )
    total, primes = curve_orders()[-2, 0]
    indices = [prod(p for p in primes if ladder(z, total // p, -2)[1].is_zero()) for z in values]
    require(sorted(indices) == [1, 1, 1, 1, 5], "incorrect orders in the quintic fibre")
    return indices


def build():
    binary_curve_classes()
    rows, counts, profiles, light, pair_count = collect()
    data = {
        "rows": certify(rows),
        "support_counts": counts,
        "minimum_weights": profiles,
        "light": light,
        "graph_union": pair_count,
        "quintic_fibre": quintic_fibre(),
    }
    print("Endomorphisms tested", sum(v for _, v in profiles), "sparse graphs", light, flush=True)
    for model in counts:
        rr = [row for row in data["rows"] if row["model"] == model]
        print(
            model,
            counts[model],
            "supports;",
            len({r["taps"] for r in rr}),
            "irreducible pairs;",
            len(rr),
            "oriented coordinate presentations",
            flush=True,
        )
    return data


def audit_affine(rows, gp):
    """Independently evaluate affine chords, endomorphisms and point orders using PARI."""
    orders = curve_orders()
    tests = []
    for row in rows:
        translate = row["model"] == "translate"
        trace, a, b = (0, 0, 0) if translate else map(int, row["model"].split(","))
        total, primes = orders[trace, row["twist"]]
        values = [
            list(row["taps"]),
            row["u"],
            row["v"],
            list(row["coordinates"]),
            trace,
            a,
            b,
            int(translate),
            row["twist"],
            total,
            list(primes),
            row["indices"],
        ]
        tests.append("checkrow(" + ",".join(map(str, values)) + ");")
    prog = r"""
n=1229;
ordcheck(E,P,h,ps,idx)={
 my(d=h,v=1,K=vecprod(ps));
 if(ellmul(E,P,h)!=[0],error("group size"));
 for(i=1,#ps,
   my(p=ps[i]);
   if(d%p==0 && ellmul(E,P,d/p)==[0],d=d/p;v=v*p));
 if(v!=idx || (h!=K && ellmul(E,P,K)==[0]),error("point order"));
};
checkrow(t,u,v,ms,tr,a,b,trans,tw,h,ps,idx)={
 my(f=Mod(1,2)*(x^n+x^t[3]+x^t[2]+x^t[1]+1),r=ffgen(f,'r),A=[1,r^u,1+r^u],B=[1,r^v,1+r^v],s=A[ms[1]]/A[ms[2]],z=B[ms[3]]/B[ms[4]]);
 my(E=if(tr==-1,ellinit([1,tw,0,0,1],r),ellinit([0,0,1,if(tr==-2,1,0),tw],r)));
 my(rhs=if(tr==-1,s+tw+1/s^2,s^3+if(tr==-2,s,0)+tw),y=rhs);
 for(i=1,(n-1)/2,y=y^4+rhs);
 if(tr==-1,y=s*y);if(trans,y=s^2*z);
 my(P=[s,y]);if(!ellisoncurve(E,P),error("ordinate"));
 ordcheck(E,P,h,ps,idx[1]);
 if(trans,my(T=[0,0],U=elladd(E,P,T),V=ellsub(E,P,T));if(U[1]!=z||s*z*V[1]!=1,error("translation"));ordcheck(E,U,h,ps,idx[2]);ordcheck(E,V,h,ps,idx[3]),
 my(F=[s^2,y^2+if(tr==-1,tw*s^2,tw)]);if(!ellisoncurve(E,F),error("twisted Frobenius"));
 my(U=elladd(E,ellmul(E,P,a),ellmul(E,F,b)));if(U[1]!=z,error("isogeny"));ordcheck(E,U,h,ps,idx[2]));
};
"""
    prog += "test()={" + "".join(tests) + 'print("verified")};\niferr(test(),e,print(e);quit(1));\n'
    run = subprocess.run([gp, "-fq", "-s", "128M"], input=prog, text=True, capture_output=True, check=False)
    require(
        run.stdout.splitlines() == ["verified"] and not run.stderr and run.returncode == 0,
        f"affine verification failed: {run.stdout} {run.stderr}",
    )
    print(f"PARI verified {len(rows)} affine presentations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--gp", nargs="?", const="gp", help="also replay the rows using affine PARI point operations"
    )
    args = parser.parse_args()
    actual = build()
    require(json.loads(json.dumps(actual)) == json.loads(RECORD.read_text()), "incorrect public receipt")
    if args.gp:
        audit_affine(actual["rows"], args.gp)
