"""Classify five-term signed monomial graphs of power and Dickson maps at degree 1229.

Run with CPython 3.11 and python-flint. Supports use their canonical reciprocal
orientation. Projectivities [A,B] denote A(T)/B(T), using binary linear masks
1=1, 2=T, 3=T+1.
"""
import json
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import gcd, prod

from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx

from check_1229_elliptic_primitive_lifts import add, half_trace, inv, mul, sqr

from check_1229_frobenius_height import read_supports
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial

MAPS = tuple(permutations((1, 2, 3), 2))
PLUS = GROUP + 2
RECEIPT = DATA / "degree-1229-toric-monomial-graphs.json"


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def linear_product(mask, linear, frobenius=1):
    product = mask if linear & 1 else 0
    if linear & 2:
        product ^= mask << frobenius
    return product


def positions(mask):
    result = []
    while mask:
        low = mask & -mask
        result.append(low.bit_length() - 1)
        mask ^= low
    return result


@cache
def specialize(constant, linear):
    """The two row intervals give all possible vertical shifts of total width N."""
    row0, row1 = positions(constant), positions(linear)
    a, b, c, d = row0[0], row0[-1], row1[0], row1[-1]
    width = max(b-a, d-c)
    results = []
    for u in range(1, N//width+1):
        lo = max(0, (b-c)*u-N)
        hi = N+(a-d)*u
        if hi < lo:
            continue
        if width*u == N:
            vertical = range(lo, hi+1)
        else:
            vertical = {(b-c)*u-N, hi}
        for v in vertical:
            if v < lo or v > hi or gcd(u, v) != 1:
                continue
            powers = sorted({i*u for i in row0} | {i*u+v for i in row1})
            if len(powers) != 5 or powers[-1]-powers[0] != N:
                continue
            taps = tuple(v-powers[0] for v in powers[1:-1])
            rev = tuple(N-v for v in reversed(taps))
            results.append((min(taps, rev), u, v, rev < taps))
    return results


def invert_input(form):
    return (form >> 1) | ((form & 1) << 1)


def census():
    atlas = set(read_supports())
    shapes = defaultdict(int)
    taps_by_family = defaultdict(set)
    hits = set()
    fixed_fibres = defaultdict(set)
    for a, b in MAPS:
        # D_m(A/B) has homogeneous numerator A*H_(m-1)+B²*H_(m-2).
        previous, current, a_power, denominator = 0, a, a, b
        for m in range(1, N+5):
            if m % 2:
                for family, numerator in (("power", a_power), ("Dickson", current)):
                    for c, d in MAPS:
                        const = (numerator if d & 1 else 0) ^ (denominator if c & 1 else 0)
                        linear = (numerator if d & 2 else 0) ^ (denominator if c & 2 else 0)
                        if const.bit_count()+linear.bit_count() != 5:
                            continue
                        shapes[family, m] += 1
                        for taps, u, v, reverse in specialize(const, linear):
                            taps_by_family[family].add(taps)
                            if v == 0:
                                fixed_fibres[family].add(taps)
                            if taps in atlas:
                                maps = (a, b, c, d)
                                if reverse:
                                    maps = tuple(invert_input(k) for k in maps)
                                hits.add((family, m, taps, u, v, maps))
            previous, current = current, linear_product(current, a) ^ linear_product(previous, b, 2)
            a_power = linear_product(a_power, a)
            denominator = linear_product(denominator, b)
    counts = {k: len(v) for k, v in taps_by_family.items()}
    light = {t: [[m, c] for (k, m), c in sorted(shapes.items()) if k == t]
             for t in ("power", "Dickson")}
    return sorted(hits), counts, light, {k: len(fixed_fibres[k]) for k in counts}


def dickson_value(x, exponent, f):
    low, high = polynomial(0), x
    for digit in format(exponent, "b"):
        middle = low*high % f + x
        low, high = (middle, high*high % f) if digit == "1" else (low*low % f, middle)
    return low


def projectivity(z, a, b, f):
    forms = (None, polynomial(1), z, z+1)
    require(not forms[b].is_zero(), "projective pole at the sparse root")
    return forms[a]*forms[b].xgcd(f)[1] % f


def known_components(value, f):
    require(not value.is_zero(), "zero multiplicative value")
    return [*[not value.pow_mod(GROUP//p, f).is_one() for p in PRIMES],
            not value.pow_mod(KNOWN, f).is_one()]


def extension_power(z, exponent):
    value = (z[0]**0, z[0]*0)
    for bit in bin(exponent)[2:]:
        value = sqr(value)
        if bit == "1":
            value = mul(value, z)
    return value


def certify_quadratic_lift(f, u, v, maps, indices, primes):
    """Construct tau upstairs independently and power the literal sparse-order lift."""
    base = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)(list(map(int, f))), var="r")
    r, zero, one = base.gen(), base.zero(), base.one()
    unit, omega = (one, zero), (zero, one)
    t, s = r**u, r**v
    a, b, c, d = maps
    inputs, outputs = (None, one, t, t+1), (None, one, s, s+1)
    x, y = inputs[a]/inputs[b], outputs[c]/outputs[d]
    h = half_trace(1/x.square() + (1 if indices else 0), N)
    tau = (x*h, x if indices else zero)
    require(add(tau, inv(tau)) == (x, zero), "incorrect quadratic torus input")
    cube = mul(sqr(tau), tau)
    require(add(cube, inv(cube)) == (y, zero), "incorrect quadratic torus output")
    for z, i in zip((tau, cube), indices or (None, None), strict=True):
        if indices:
            order = PLUS//i
            require(extension_power(z, order) == unit and
                    all(extension_power(z, order//p) != unit for p in primes if order % p == 0),
                    "incorrect explicit nonsplit order")
        else:
            require(z[1] == zero and z[0]**GROUP == one and
                    all(z[0]**(GROUP//p) != one for p in PRIMES) and z[0]**KNOWN != one,
                    "incorrect explicit split order components")
    if indices is None:
        return None
    if (a, b) == (1, 2):
        z = inv(add(unit, tau))
        norm_power = u
    else:
        z = add(add(unit, tau), sqr(tau))
        if (a, b) == (3, 2):
            z = mul(omega, inv(z))
        else:
            require((a, b) == (3, 1), "unexpected nonsplit chart")
        norm_power = 2*u
    torus = extension_power(z, GROUP)
    require(gcd(norm_power, GROUP) == 1 and extension_power(z, PLUS) == (r**norm_power, zero)
            and extension_power(torus, PLUS) == unit
            and all(extension_power(torus, PLUS//p) != unit for p in primes),
            "wrong norm or incomplete torus projection in the sparse-order lift")
    return norm_power


def certify(rows):
    primes = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(len(set(primes)) == 4 and prod(primes) == PLUS and
            all(fmpz(p).is_prime() for p in primes), "incorrect norm-one group factorization")
    checked = []
    for family, m, taps, u, v, maps in rows:
        require(family == "Dickson" and m == 3, "unexpected surviving map")
        a, b, c, d = maps
        f = modulus(N, taps)
        require(irreducible(f), "reducible candidate")
        r = polynomial(2)
        ru, rv = r.pow_mod(u, f), r.pow_mod(v, f)
        x, y = projectivity(ru, a, b, f), projectivity(rv, c, d, f)
        require(y == (x**3+x) % f and not x.is_zero() and not y.is_zero(),
                "incorrect specialized Dickson equation")
        # Expand x(x+1)^2/y in the three projective linear forms at r^u and r^v.
        word = [(a, 1, u), (a^b, 2, u), (b, -3, u), (c, -1, v), (d, 1, v)]
        exponent = -sum(j*w for mask, w, j in word if mask == 2)
        alpha = sum(w for mask, w, _ in word[:3] if mask == 3)
        beta = sum(w for mask, w, _ in word[3:] if mask == 3)
        require(gcd(exponent, GROUP) == 1 and (1+ru).pow_mod(alpha % GROUP, f) *
                (1+rv).pow_mod(beta % GROUP, f) % f == r.pow_mod(exponent % GROUP, f),
                "incorrect order-preserving binomial identity")
        require(all(all(known_components(z, f)) for z in (r, x, y, 1+ru, 1+rv)),
                "missing a known prime or a trivial cofactor projection")
        nonsplit = dickson_value(x, PLUS, f).is_zero()
        if nonsplit:
            indices = []
            for z in (x, y):
                require(dickson_value(z, PLUS, f).is_zero(), "incorrect norm-one lift")
                indices.append(prod(p for p in primes if dickson_value(z, PLUS//p, f).is_zero()))
            require(indices[1] == indices[0]*gcd(3, PLUS//indices[0]), "incorrect cubic image order")
        else:
            indices = None
            for z in (x, y):
                require(dickson_value(z, GROUP, f).is_zero() and
                        all(not dickson_value(z, GROUP//p, f).is_zero() for p in PRIMES) and
                        not dickson_value(z, KNOWN, f).is_zero(), "incorrect split lift components")
        norm_power = certify_quadratic_lift(f, u, v, maps, indices, primes)
        checked.append(dict(taps=taps, u=u, v=v, maps=maps, binomials=[alpha, beta, exponent],
                            nonsplit_indices=indices, full_torus_lift_norm_exponent=norm_power))
    return checked


def build():
    hits, counts, light, fixed = census()
    return dict(rows=certify(hits), support_counts=counts, five_term_graphs=light,
                fixed_output_counts=fixed)


if __name__ == "__main__":
    actual = json.loads(json.dumps(build()))
    require(actual == json.loads(RECEIPT.read_text()), "incorrect toric graph receipt")
    print("Canonical supports before irreducibility:", actual["support_counts"])
    for row in actual["rows"]:
        print(tuple(row["taps"]), row["nonsplit_indices"] or "split", row["binomials"])
