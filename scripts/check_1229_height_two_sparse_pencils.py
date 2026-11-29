"""Verify eight height-two subline eliminations of actual sparse-root factors."""
import argparse
import gzip
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, Q, binary_polynomial, bits, quadratic_constants, scalar
from check_degree_1229 import KNOWN
from check_factor_base import DATA
from period_coordinate import CANDIDATES, DEGREE


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def pencil_through(p, u, v, base, ring):
    """Return whether a nonsingular Hermitian source contains this place."""
    if p.degree() == 3:
        # With leading compact coefficient set to one, projective reality
        # forces B=1. The cubic fixes C=p[2]+1 and the coefficient of T fixes A.
        c = p[2]+1
        a = (p[1]+v+c)/u
        return p[0] == u+c*v and a*c != 1
    t = ring.gen()
    h1 = t*t+t+v
    conjugate = t.pow_mod(Q*Q, p)
    eta = conjugate+t
    if eta.degree() < 1:
        eta = conjugate*t % p
    eta_q = eta.pow_mod(Q, p)
    require(eta != eta_q, "no relative quadratic basis element")
    cols = [u*t, ring([u])+t*h1, (u*eta+eta_q*t*h1) % p, h1]
    matrix = [[col[i] for col in cols] for i in range(4)]
    pivots = []
    for col in range(4):
        j = len(pivots)
        k = next((k for k in range(j, 4) if not matrix[k][col].is_zero()), None)
        if k is None:
            continue
        matrix[k], matrix[j] = matrix[j], matrix[k]
        scale = 1/matrix[j][col]
        matrix[j] = [v*scale for v in matrix[j]]
        for k in range(4):
            if k != j:
                scale = matrix[k][col]
                matrix[k] = [v+scale*w for v, w in zip(matrix[k], matrix[j], strict=True)]
        pivots.append(col)
    if len(pivots) == 4:
        return False
    require(len(pivots) == 3, "larger-than-observed kernel needs explicit projective enumeration")
    free, = set(range(4))-set(pivots)
    sol = [base.zero() for _ in range(4)]
    sol[free] = base.one()
    for j, col in enumerate(pivots):
        sol[col] = matrix[j][free]
    a, b0, b1, c = sol
    b = b0 + eta*b1
    return b.pow_mod(Q+1, p) != ring([a*c])


def run_census(backend, models, coefficients, base, ring, expected, jobs):
    def collect(item):
        (u, v), model, name = item
        inputs = [int(model["relative_modulus_packed_hex"], 16), int(model["sparse_root_hex"][name], 16)]
        result = subprocess.run([backend, "census"], input=" ".join(map(str, inputs)),
                                text=True, capture_output=True, check=True)
        return u, v, name, result.stdout
    tasks = [(key, model, name) for key, model in models.items() for name in ("product", "seroussi")]
    places = set()
    selected = set()
    by_degree = Counter()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for u, v, name, output in pool.map(collect, tasks):
            for line in output.splitlines():
                j, *raw = map(int, line.split())
                key = ((u,v,name),j,tuple(raw))
                require(key not in places, "duplicate incidence")
                places.add(key)
                d = len(raw)-1
                require(d in (3,4) and 0 <= j < DEGREE, "invalid census row")
                by_degree[d] += 1
                p = ring([coefficients[i] for i in raw])
                if pencil_through(p, coefficients[u], coefficients[v], base, ring):
                    selected.add(key)
    require(by_degree == {3: 4003, 4: 3029} and selected == expected, "incorrect height-two incidence census")
    print("Exhausted 4,003 distinct cubic incidences and 3,029 quartic incidences.")


def verify(args):
    with gzip.open(CERTIFICATE, "rt") as stream:
        archive = json.load(stream)
    witnesses = json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
    models = {(row["u"], row["v"]): row for row in archive["models"]}
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    small = fq_default_poly_ctx(base)
    larger, large = quadratic_constants()
    theta = scalar(archive["constant_generator_in_quadratic_extension"], larger)
    coefficients = [scalar(i, base) for i in range(Q)]
    inclusion = [binary_polynomial(i, large)(theta) for i in range(Q)]
    inverse = {bits(value): coefficients[i] for i, value in enumerate(inclusion)}
    require(len(inverse) == Q and theta**10+theta**3+1 == 0, "invalid scalar inclusion")

    def restrict(f):
        return small([inverse[bits(c)] for c in f])

    def conjugate(f):
        return large([c**Q for c in f])

    unit = larger.gen()**(Q-1)
    require(unit**(Q+1) == 1 and all(unit**((Q+1)//p) != 1 for p in [5, 41]),
            "incorrect unit-circle generator")
    root = large.gen()
    x = small.gen()
    y = x**Q
    available = {}
    counts = {3: 0, 4: 0}
    identities = set()
    for rec in witnesses:
        u, v, name, j = rec["u"], rec["v"], rec["root"], rec["j"]
        model = models[u, v]
        key = (u, v, name)
        if key not in available:
            mask = int(model["relative_modulus_packed_hex"], 16)
            g = small([coefficients[(mask >> (10*i)) & 1023] for i in range(DEGREE+1)])
            r = binary_polynomial(int(model["sparse_root_hex"][name], 16), small) % g
            require((1+sum((r.pow_mod(k, g) for k in (*CANDIDATES[name], DEGREE)), small.zero())).is_zero(),
                    "incorrect sparse root")
            require((x*(y*y+y+coefficients[v])+coefficients[u]) % g == 0, "incorrect field equation")
            available[key] = g, r
        g, r = available[key]
        p = small([coefficients[c] for c in rec["p"]])
        d = p.degree()
        require(0 <= j < DEGREE and d in counts and p.is_monic() and p.is_irreducible()
                and (r.pow_mod(1 << j, g) % p).is_zero(), "missing irreducible sparse factor")
        a, b, c = inclusion[rec["a"]], scalar(rec["b"], larger), inclusion[rec["c"]]
        require(not a.is_zero() and a*c != b**(Q+1), "invalid norm circle")
        b, c = b/a, c/a
        radius = (b**(Q+1)+c)**(Q//2)
        source = large.one()
        point = radius
        for _ in range(Q+1):
            source *= root + b**Q + point
            point *= unit
        require(source == root**(Q+1)+b*root+b**Q*root**Q+c, "source root product")
        denominator = root*root+root+inclusion[v]
        compact = (root+b)*inclusion[u]+(b**Q*root+c)*denominator
        over_k = large([inclusion[i] for i in rec["p"]])
        target_common = over_k.gcd(compact)
        require(target_common.degree() == (2 if d == 4 else 3), "wrong individual target degree")
        residual = compact // target_common
        require(compact == target_common*residual and residual.degree() == (1 if d == 4 else 0),
                "incorrect residual after elimination")
        source_norm, compact_norm = restrict(source*conjugate(source)), restrict(compact*conjugate(compact))
        multiplicity = 1 if d == 4 else 2
        quotient, rem = divmod(compact_norm, p**multiplicity)
        require(rem.is_zero() and quotient.degree() == 6-d*multiplicity, "incorrect norm factorization")
        factor_base_residual = large([inclusion[bits(c)] for c in quotient])
        require(all(f.degree() == 1 for f, _ in factor_base_residual.factor()[1])
                and all(f.degree() == 1 for f, _ in denominator.factor()[1]), "unsplit remainder")
        # The product lies in F_q[X]. Evaluate its original-field equation without
        # making a choice of generator or using a discrete logarithm.
        lhs = (source_norm * (y*y+y+coefficients[v])**2) % g
        rhs = ((p**multiplicity*quotient).compose_mod(y, g))
        require(lhs == rhs and not lhs.is_zero(), "false signed-product field identity")
        counts[d] += 1
        identities.add((key, j, tuple(rec["p"])))
        print(f"{name} j={j}, model ({u},{v}), degree {d}, residual degree {residual.degree()}.")
    require(counts == {3: 2, 4: 6} and len(identities) == 8, "incomplete witness list")
    print("Verified eight sparse factors, eight 1025-point source products, and eight original-field identities.")

    if args.census:
        run_census(args.census.resolve(), models, coefficients, base, small, identities, args.jobs)
    if args.orders:
        def check_order(rec):
            m = models[rec["u"], rec["v"]]
            params = [int(m["binary_modulus_hex"], 16), int(m["constant_generator_hex"], 16), KNOWN, *rec["p"]]
            result = subprocess.run([args.orders.resolve(), "orders"], input=" ".join(map(str, params)),
                                    text=True, capture_output=True, check=True)
            require(result.stdout.strip() == "verified", "unverified order projection")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(check_order, witnesses))
        print("All eight norms passed the four prime-index tests and the nontrivial-cofactor test.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, metavar="BACKEND", help="exhaust cubic and quartic places")
    parser.add_argument("--orders", type=Path, metavar="BACKEND", help="check the order projections")
    parser.add_argument("--jobs", type=int, default=2)
    parsed = parser.parse_args()
    if parsed.jobs < 1:
        parser.error("--jobs must be positive")
    verify(parsed)
