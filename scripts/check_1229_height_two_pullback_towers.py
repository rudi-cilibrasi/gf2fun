"""Verify the finite and infinite quadratic pullback towers for the Seroussi root.

Run with python-flint. The four primes are stored over the same F_1024 power
basis as the model archive. Large iterates are certified by their finite trace
orbits. The checker also factors small pullbacks directly as controls.
"""

import gzip
import json
from fractions import Fraction
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial, bits, scalar
from check_1229_height_two_place_halves import require, unpack
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial


ORBIT_DATA = {
    (3, 1019): (29, 20, 293, 229),
    (6, 246): (5, 43, 670, 435),
    (6, 285): (6, 27, 1, None),
    (6, 454): (13, 16, 72, 173),
    (7, 88): (5, 27, 110, 275),
}


def trace_orbit(u, v):
    b, c, e = u-u, u, v
    seen = {}
    states = []
    while bits(b) not in seen:
        seen[bits(b)] = len(states)
        states.append((b, c, e))
        h = b*b+b+v
        require(not h.is_zero(), "pole on the coefficient-field orbit")
        b, e = u/h, c/h
        c = b*e
    tail = seen[bits(b)]
    period = len(states)-tail
    multiplier = c/states[tail][1]
    require(e == multiplier*states[tail][2], "incorrect return of the constant term")
    return states, tail, period, multiplier


def binary_rank(values):
    pivots = {}
    for value in values:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def certify_orbit(u, v):
    states, tail, period, multiplier = trace_orbit(u, v)
    expected_tail, expected_period, mask, maximum = ORBIT_DATA[bits(u), bits(v)]
    require((tail, period, bits(multiplier)) == (expected_tail, expected_period, mask),
            "incorrect critical orbit")
    if maximum is None:
        require(multiplier.is_one(), "infinite case must have identical trace tests on return")
        return states, None
    powers = [bits(multiplier**j) for j in range(10)]
    require(binary_rank(powers) == 10 and maximum == tail+10*period, "incorrect finite bound")
    checks = list(states[:tail])
    for i in range(11):
        scale = multiplier**i
        checks.extend((b, scale*c, scale*e) for b, c, e in states[tail:])
    return checks, maximum


def height(poly, checks):
    deriv = poly.derivative()
    ratios = {}
    for j, (b, c, e) in enumerate(checks):
        index = bits(b)
        if index not in ratios:
            value = poly(b)
            if value.is_zero():
                return j
            ratios[index] = deriv(b)/value
        term = c*ratios[index]
        if poly.degree() % 2:
            term += e
        if not int(term.trace()):
            return j
    return None


def pullback(poly, u, v):
    ring = poly.context()
    t = ring.gen()
    h = t*t+t+v
    # h^d P(u/h), evaluated homogeneously by Horner's rule.
    value = ring([poly[0]])
    power = u
    for i in range(1, poly.degree()+1):
        value = value*h+power*poly[i]
        power *= u
    return value.monic()


def check_controls(ring, scalars):
    for vmask in (246, 285):
        u, v = scalars[6], scalars[vmask]
        checks, _ = certify_orbit(u, v)
        for t in (2, 13, 94, 152, 165, 514):
            p = ring.gen()+scalars[t]
            predicted = height(p, checks)
            for i in range(1, 9):
                q = pullback(p, u, v)
                require(q.degree() == 2*p.degree() and q.is_irreducible() == (predicted is None or i <= predicted),
                        "direct irreducibility control disagrees with trace")
                if predicted is not None and i > predicted:
                    break
                p = q


def check_orders():
    models = json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
    row, = [m for m in models if m["q"] == 1024]
    field = polynomial(int(row["modulus_hex"], 16))
    root = polynomial(int(row["sparse_root_hex"]["seroussi"], 16))
    bridge = json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())
    w0_mask, = [r["power_basis_hex"] for r in bridge["elements"] if r["name"] == "W0"]
    w0 = polynomial(int(w0_mask, 16))
    failures = {}
    for p in PRIMES:
        target = root.pow_mod(10*(GROUP//p), field)
        step = w0.pow_mod(640*(GROUP//p), field)
        shift = polynomial(1)
        bad = []
        for i in range(436):
            if target == shift:
                bad.append(i)
            shift = shift*step % field
            step = step.pow_mod(2048, field)
        failures[p] = bad
    print("Known-prime failures for the Seroussi seed:", failures, flush=True)
    geometric_sum = 0
    term = 1
    for i in range(436):
        require(gcd(1-640*geometric_sum, GROUP) == 1, "imprimitive norm in anchor tower")
        geometric_sum = (geometric_sum+term) % GROUP
        term = 2048*term % GROUP
    require(gcd(GROUP, 2047) == gcd(GROUP, 640) == 1 and
            all(gcd(pow(2048, j, GROUP)-1, GROUP) == 1 for j in range(1, 1229)),
            "nonunit difference between norm exponents")
    require(pow(1024, 1229, GROUP) == pow(2048, 1229, GROUP) == 1, "incorrect norm period")
    return failures


def check():
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    scalars = [scalar(i, base) for i in range(1024)]
    ring = fq_default_poly_ctx(base)
    with gzip.open(CERTIFICATE, "rt") as stream:
        models = {(m["u"],m["v"]):m for m in json.load(stream)["models"]}
    require(set(models) == set(ORBIT_DATA), "incomplete model census")
    certificates = {key:certify_orbit(scalars[key[0]], scalars[key[1]]) for key in models}
    check_controls(ring, scalars)
    records = json.loads((DATA/"degree-1229-height-two-pullback-towers.json").read_text())
    expected = {(246,"anchor"), (246,"seroussi"), (285,"generator"), (285,"seroussi")}
    require(len(records) == len(expected) and {(r["model"][1],r["target"]) for r in records} == expected,
            "missing seed")
    for r in records:
        key = tuple(r["model"])
        model = models[key]
        field = unpack(int(model["relative_modulus_packed_hex"], 16), ring, scalars)
        p = unpack(int(r["monic_packed_hex"], 16), ring, scalars)
        checks, maximum = certificates[key]
        target = r["target"]
        if target == "anchor":
            value = ring.gen()**2
        elif target == "generator":
            value = binary_polynomial(int(model["certified_generator_hex"],16),ring) % field
        else:
            value = binary_polynomial(int(model["sparse_root_hex"]["seroussi"],16),ring) % field
            require(sum((value.pow_mod(i,field) for i in (2,6,15,1229)),ring.one()).is_zero(),
                    "wrong sparse root")
        require(p.is_monic() and p.degree() == r["degree"] == (1280 if key[1]==246 else 1264)
                and p % field == value and p.is_irreducible(), "bad seed or original-field value")
        require(height(p, checks) == maximum, "wrong pullback height")
        print(f"Model {key}, {target}: degree {p.degree()}, "
              f"{'all pullbacks irreducible' if maximum is None else f'exactly {maximum} successful pullbacks'}.",
              flush=True)
    failures = check_orders()
    require(all(not bad for bad in failures.values()), "unexpected primary failure")
    for tail, period, _, bound in ORBIT_DATA.values():
        d, constraints = (255, tail+period) if bound is None else (335, bound)
        degree_modulus = 1229+2*(tail+period)
        require((1 << (5*d)) > (GROUP << constraints)*(degree_modulus+3),
                "character-sum bound does not give a prime")
    require(30*1229 < min(PRIMES) and COFACTOR.bit_length()==943, "incorrect simultaneous-shift bound")
    surviving = 1-1229*(Fraction(1, 36871)+Fraction(1, 46703)+Fraction(15, 2**64))
    error = Fraction((1+17*36)*1298*2**33, 2**55)
    require(surviving-error > Fraction(3, 4), "insufficient degree-eleven prime-count margin")
    print("All 436 anchor norms are primitive. At least 423 of the 436 Seroussi norms are primitive.")


if __name__ == "__main__":
    check()
