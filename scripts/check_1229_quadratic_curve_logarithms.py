"""Verify common-field logarithms for three degree-1229 genus-zero specializations."""
import json
from math import prod

from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from check_quadratic_pentanomial_curves import MIXED_MODELS
from period_coordinate import coordinate

# Taps here specify the orientation used in the Laurent equation.
CASES = (
    ((613, 622, 1190), (3, -12, 1), -613, 3, 0x1f1b),
    ((625, 958, 1104), (1, -10, -5), -146, 125, 0x1f),
    ((310, 620, 919), (1, 0, 1), 310, 919, None),
)


def verify():
    cert = json.loads((DATA / "degree-1229-quadratic-curve-logarithms.json").read_text())
    model = next(r for r in json.loads((DATA / "degree-1229-frobenius-models.json").read_text()) if r["q"] == 1024)
    anchor = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    require(model["modulus_hex"] == anchor["modulus_hex"], "generator field mismatch")
    field = polynomial(int(anchor["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    m = prod(PRIMES[:3])
    base = polynomial(2).pow_mod(GROUP//m, field)
    require(cert["modulus"] == m and base.pow_mod(m, field) == 1 and
            all(base.pow_mod(m//p, field) != 1 for p in PRIMES[:3]), "wrong projection order")

    def check_log(value, e):
        require(0 <= e < m and value.pow_mod(GROUP//m, field) == base.pow_mod(e, field),
                "incorrect projected power")

    def check_receipt(value, receipt):
        e = receipt["exponent"]
        check_log(value, e)
        check_collision(receipt["collision"], e % PRIMES[2], PRIMES[2])
        return e

    for row, (taps, shape, u, v, extra) in zip(cert["rows"], CASES, strict=True):
        require((tuple(row["taps"]), tuple(row["shape"]), row["u"], row["v"]) == (taps, shape, u, v),
                "unexpected sparse model")
        f = modulus(N, taps)
        r = polynomial(int(row["root_hex"], 16))
        require(f.compose_mod(r, field) == 0 and coordinate(f).compose_mod(r, field) == period,
                "wrong common-field root or Gauss orientation")
        d, s, t = shape
        T, Y = r.pow_mod(v, field), r.pow_mod(u % GROUP, field)
        B = 1+T.pow_mod(d, field)
        C = polynomial(0)
        for j in MIXED_MODELS[shape]:
            C += T.pow_mod(j % GROUP, field)
        require(B != 0 and (Y*Y+B*Y+T.pow_mod(s % GROUP, field)+T.pow_mod(t % GROUP, field)) % field == 0,
                "incorrect original-field quadratic")
        w = (Y+C)*B.xgcd(field)[1] % field
        successor = w+1
        quad = (w*w+w+1) % field
        require((T*w*successor) % field == quad, "incorrect parametrization")
        receipts = row["receipts"]
        H = check_receipt(r, receipts["root"])
        A = check_receipt(w, receipts["w"])
        B1 = check_receipt(successor, receipts["w1"]) if extra is not None else -u*H % m
        check_log(successor, B1)
        Q = (v*H+A+B1) % m
        check_log(quad, Q)
        derived = {"w_plus_one": B1, "quadratic": Q}
        if extra is None:
            require(Y*successor % field == 1, "incorrect linear inverse")
        else:
            P = polynomial(extra)
            require(irreducible(P), "incorrect irreducible factor")
            h = P.compose_mod(w, field)
            a, b, c = (2, 3, 6) if d == 3 else (6, 1, 5)
            require(Y*successor**b*quad**c % field == w**a*h % field, "incorrect factorization of Y")
            e = (u*H-a*A+b*B1+c*Q) % m
            check_log(h, e)
            derived.update(factor_mask=extra, factor_log=e)
        require(row["derived"] == derived, "archived derived logarithms disagree")
        print(f"{taps}: root logarithm {H}, parameter logarithm {A} modulo {m}.")


if __name__ == "__main__":
    verify()
