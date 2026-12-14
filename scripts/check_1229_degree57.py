"""Verify the two degree-57 norms and the orders in their families of translates."""
import json
from itertools import product
from math import gcd

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_norm_height import checked_norm, sparse_root
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import DEGREE, mask_of


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def verify(name, row, field, logs):
    root = sparse_root(name, field)
    g = polynomial(2)
    j, s = row["frobenius"], row["multiplier_power"]
    shift, conjugate = divmod(row["index"], DEGREE)
    require((j, s) == (conjugate, 149*shift) and s > 0 and row["multiplier_hex"] == "0x2",
            "wrong search parameters")
    parent = checked_norm(row["unknown"], 57)
    u, v = (polynomial(int(row[f"known_{side}_hex"], 16)) for side in ("numerator", "denominator"))
    require((u.degree(), v.degree()) == (40, 60), "unexpected cofactor degrees")
    r = root.pow_mod(1 << j, field)
    require((r*g.pow_mod(s, field)*v - parent*u) % field == 0, "incorrect full field identity")

    exponents = []
    for part in (u, v):
        for f, m in part.factor()[1]:
            require(f.degree() == 20 and m == 1, "unexpected factor type")
            e = logs[mask_of(f)]
            require(g.pow_mod(e, field) == f, "incorrect complete logarithm")
            exponents.append(e)
    exponents.append(s)
    offset = (sum(exponents[:2]) - sum(exponents[2:])) % GROUP
    require(offset == int(row["offset"]) and parent*g.pow_mod(offset, field) % field == r,
            "incorrect full offset")
    for coefficients in product(range(-2, 3), repeat=6):
        if any(coefficients):
            e = sum(a*b for a, b in zip(coefficients, exponents, strict=True))
            require(gcd(e, GROUP) == 1, "a ratio of distinct translates is imprimitive")

    # Test all 729 translates of r by meeting the first three exponents
    # against the last three in each prime-order quotient.
    for prime in PRIMES:
        power = GROUP // prime
        base = g.pow_mod(power, field)
        target = r.pow_mod(power, field)

        def triples(group):
            values = [polynomial(1)]
            for e in group:
                choices = [base.pow_mod(k*e % prime, field) for k in (-1, 0, 1)]
                values = [a*b % field for a in values for b in choices]
            return values

        right = {mask_of(a) for a in triples(exponents[3:])}
        require(all(mask_of(a*target % field) not in right for a in triples(exponents[:3])),
                f"one translate fails at {prime}")
    print(f"{name} j={j} s={s}, degree 57, all 15624 differences and 729 translates checked")


def main():
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == DEGREE and irreducible(field), "invalid generator field")
    rows = json.loads((DATA / "degree-1229-degree57.json").read_text())
    logs = full_logarithms()
    for name in ("product", "seroussi"):
        verify(name, rows[name], field, logs)


if __name__ == "__main__":
    main()
