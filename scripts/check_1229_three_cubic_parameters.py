"""Check three sparse roots on the same binary cubic parametrization.

Requires python-flint 0.9.0, NumPy and SymPy. Add --heights for all degree-1229
Euclidean reconstructions in the parameter and calibrated generator fields.
For --catalogue, compile check_1229_three_cubic_catalogue.cpp with C++17, -O3
and -lntl -lgmp. Pass its path and the individual.txt generated with --export
by check_1229_complete_real_secants.py.
"""
import argparse
from hashlib import file_digest
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx

from check_1229_elliptic_monomial_graphs import specialize
from check_1229_four_term_multiples import canonical_fraction
from check_1229_frobenius_height import read_supports
from check_1229_frobenius_models import power_basis_expression
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from check_three_point_sparse_pullbacks import R, X, mask_of, mask_polynomial, require
from period_coordinate import coordinate

# Interior taps, exponents of U and V, best Frobenius shift, exponents on U,V.
CASES = (
    ((139, 406, 417), 139, 406, 7, -2, 1),
    ((163, 370, 489), 163, 370, 8, 22, -9),
    ((407, 415, 681), 274, -407, 3, 3, 2),
)
CUBIC = X**3 + X**2 + 1
# Row is the input coordinate, column the target, in the order g,z1,z2,z3.
CROSS_HEIGHTS = ((0, 610, 608, 610), (609, 0, 610, 609),
                 (610, 610, 0, 609), (609, 608, 609, 0))


def signed_census():
    atlas = set(read_supports())
    terms = ((0, 0), (1, 0), (3, 0), (0, 1), (3, 2))
    supports, hits = set(), set()
    for sx in (-1, 1):
        for sy in (-1, 1):
            points = [(sx*i, sy*j) for i, j in terms]
            a, b = min(i for i, j in points), min(j for i, j in points)
            shape = tuple(sorted((i-a, j-b) for i, j in points))
            for taps, reverse, x, y in specialize(shape):
                supports.add(taps)
                if taps in atlas:
                    factor = -1 if reverse else 1
                    hits.add((taps, sx*x*factor, sy*y*factor))
    require(len(supports) == 410 and hits == {row[:3] for row in CASES},
            "incorrect signed monomial census")


def parameter_modulus(v, e):
    if e < 0:
        return (X+1)**(-e) * CUBIC**v + X**(-2*e)
    return X**(2*e) * CUBIC**v + (X+1)**e


def closest(value, field):
    """Minimum height of a rational function over all binary conjugates."""
    best = N
    original = value
    for _ in range(N):
        a, b = canonical_fraction(value, field)
        best = min(best, max(a.degree(), b.degree()))
        value = value*value % field
    require(value == original, "incomplete conjugacy orbit")
    return best


def checked_parameters():
    model, = (m for m in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if m["q"] == 1024)
    reference = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    require(model["modulus_hex"] == reference["modulus_hex"], "wrong calibrated generator")
    common = polynomial(int(model["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    roots, zs, cubics = [], [], []
    for taps, v, e, j, k, h in CASES:
        field = modulus(N, taps)
        a = coordinate(field)
        coefficients = power_basis_expression(mask_of(a), 2, mask_of(field))
        r = coefficients.compose_mod(period, common)
        require(field.compose_mod(r, common).is_zero() and a.compose_mod(r, common) == period,
                "incorrect common sparse-root coordinates")
        u, V = r.pow_mod(v, common), r.pow_mod(e % GROUP, common)
        z = (1+u+u*u+u*u*V) % common
        require(z*z*u % common == z+1 and (z**3+z*z+1) % common == V,
                "incorrect parameter or cubic power")
        F = parameter_modulus(v, e)
        require(F.degree() == N and F.is_irreducible() and
                polynomial(mask_of(F)).compose_mod(z, common).is_zero(), "wrong parameter modulus")
        require(gcd(e*v, GROUP) == 1 and V.pow_mod(v*pow(e, -1, GROUP) % GROUP, common) == u
                and v*k+e*h == 1 << j and
                u.pow_mod(k % GROUP, common)*V.pow_mod(h % GROUP, common) % common == r.pow_mod(1 << j, common),
                "wrong whole-root fraction")
        require(all(r.pow_mod(GROUP//p, common) != 1 for p in PRIMES) and
                r.pow_mod(KNOWN, common) != 1, "incorrect sparse order components")
        roots.append(r)
        zs.append(z)
        cubics.append(V)
    return common, roots, zs, cubics


def compare_heights(common, roots, zs, cubics):
    sources = [polynomial(2), *zs]
    common_mask = mask_of(common)
    for i, source in enumerate(sources):
        F = mask_polynomial(common_mask) if i == 0 else parameter_modulus(*CASES[i-1][1:3])
        def height(target):
            expr = target if i == 0 else power_basis_expression(mask_of(source), mask_of(target), common_mask)
            require(expr.compose_mod(source, common) == target, "incorrect height-test coordinates")
            return closest(mask_polynomial(mask_of(expr)), F)
        for j, target in enumerate(sources):
            if i != j:
                require(height(target) == CROSS_HEIGHTS[i][j], "wrong cross-coordinate minimum")
        if i:
            require(height(roots[i-1]) == (7, 71, 9)[i-1], "wrong whole-root minimum")
        else:
            require([height(V) for V in cubics] == [609, 608, 608], "wrong calibrated cubic minima")
    print("Verified all 18 height minima over the full Frobenius orbits.")


def compare_cofactor_orbits(common, roots, zs, cubics):
    g = polynomial(2)
    values = [g, polynomial(13), *roots, *zs, *cubics]
    projected = [x.pow_mod(KNOWN, common) for x in values]
    for i, x in enumerate(projected):
        require(not x.is_one(), "trivial cofactor projection")
        other = projected[:i] + [v.xgcd(common)[1] % common for v in projected[:i]]
        y = x
        for _ in range(N):
            require(y not in other, "shared signed cofactor orbit")
            y = y*y % common
        require(y == x, "incorrect cofactor orbit")
    print("The 11 signed cofactor orbits, including g and D(g), are disjoint.")


def compare_catalogue(backend, catalogue, common, roots, zs, cubics):
    receipt = json.loads((DATA/"degree-1229-complete-real-secants.json").read_text())
    with catalogue.open("rb") as source:
        require(file_digest(source, "sha256").hexdigest() == receipt["tables"]["individual"]["sha256"],
                "wrong numerical catalogue")
    # This control forces inversion and a nonzero Frobenius shift on an archived place.
    control = polynomial(7).pow_mod(GROUP-(1 << 37), common)
    values = [polynomial(2), polynomial(13), *roots, *zs, *cubics, control]
    payload = "\n".join(map(str, [mask_of(common), KNOWN, *(mask_of(v) for v in values)]))+"\n"
    run = subprocess.run([backend.resolve(), catalogue.resolve()], input=payload, text=True,
                         capture_output=True, check=True)
    require(run.stdout.splitlines() == ["2 0 1 0", "7 11 -1 1192", "rows 178163"],
            "incorrect signed catalogue intersections")
    print("178,163 cofactor exponents checked. Only the two positive controls matched.")


def cubic_lifts():
    q = GROUP+1
    size = q*q+q+1
    primes = json.loads((DATA/"degree-1229-weighted-cubic-fibres.json").read_text())["relative_primes"]
    known = prod(primes)
    require(len(set(primes)) == len(primes) == 7 and primes[0] == 7 and
            all(fmpz(p).is_prime() for p in primes) and size % known == 0 and
            gcd(size//known, known) == gcd(size, GROUP) == 1, "wrong relative arithmetic")
    for i, (taps, v, e, j, _, _) in enumerate(CASES):
        F = fq_default_ctx(modulus=1+X**N+sum(X**k for k in taps), fq_type="FQ_NMOD")
        r = F.gen()
        u, V = r**v, r**e
        z = 1+u+u*u+u*u*V
        ring = fq_default_poly_ctx(F)
        t = ring.gen()
        f = t**3+t**2+1
        linear = t+ring(z)
        require(f.is_irreducible() and linear.pow_mod(size, f) == V, "wrong affine cubic norm")
        raw = linear.pow_mod(GROUP, f)
        missing = [p for p in primes if raw.pow_mod(size//p, f).is_one()]
        require(missing == ([7] if i == 0 else []) and not raw.pow_mod(known, f).is_one(),
                "wrong relative components of the affine factor")
        scalar, rem = divmod(1-e, 3)
        lift = linear*ring(r**scalar)
        if missing:
            lift *= t
        require(rem == 0 and lift.pow_mod(size, f) == r, "incorrect prescribed norm")
        torus = lift.pow_mod(GROUP, f)
        require(torus.pow_mod(size, f).is_one() and not torus.pow_mod(known, f).is_one() and
                all(not torus.pow_mod(size//p, f).is_one() for p in primes),
                "missing relative component in a prescribed lift")
        if i == 2:
            short = linear**2*ring(u)
            require(short.pow_mod(size, f) == r**(1 << j) and
                    short.pow_mod(GROUP, f) == raw.pow_mod(2, f), "incorrect height-three norm")
    print("All three explicit lifts have norm r and pass the seven relative prime tests.")


def septic_parameter(heights):
    field = modulus(N, (270, 546, 681))
    r = polynomial(2)
    w = r.pow_mod(GROUP-546, field) + r.pow_mod(GROUP-411, field)
    seventh = 1+X**4*(X+1)**3
    F = seventh**137*(X*(X+1))**135+1
    d = (w*w+w) % field
    value = polynomial(mask_of(seventh)).compose_mod(w, field)
    require(seventh.is_irreducible() and F.is_irreducible() and F.degree() == N and
            polynomial(mask_of(F)).compose_mod(w, field).is_zero() and d == r.pow_mod(137, field)
            and value == r.pow_mod(GROUP-135, field) and value*d % field == r*r
            and gcd(135*137, GROUP) == 1, "incorrect one-septic root identity")
    if heights:
        rep = power_basis_expression(mask_of(w), 2, mask_of(field))
        require(rep.compose_mod(w, field) == r and closest(mask_polynomial(mask_of(rep)), F) == 9,
                "wrong septic-coordinate height")
    print("The septic times two linear factors gives the square of the fourth sparse root.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--heights", action="store_true", help="replay all Frobenius minima (several minutes)")
    parser.add_argument("--catalogue", nargs=2, type=Path, metavar=("BACKEND", "INDIVIDUAL"),
                        help="compare the signed cofactor orbits to the real-secant exponent table")
    args = parser.parse_args()
    signed_census()
    fields = checked_parameters()
    print("410 signed reciprocal supports, three irreducible pairs, three cubic powers.")
    compare_cofactor_orbits(*fields)
    cubic_lifts()
    septic_parameter(args.heights)
    if args.heights:
        compare_heights(*fields)
    if args.catalogue:
        compare_catalogue(*args.catalogue, *fields)
