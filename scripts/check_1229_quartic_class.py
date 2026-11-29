"""Verify the quartic ideal class of the degree-1229 cofactor and its inert quintic.

PARI/GP is required. The optional --torus replay uses several GB of memory.
Run with uv run --no-project --with gmpy2 --with python-flint==0.9.0 python
scripts/check_1229_quartic_class.py --torus
"""

import argparse
import ast
import json
import subprocess
from math import gcd
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly

from check_1229_prime_power_exceptions import balanced_product, maximal_power, prime_interval
from check_degree_1229 import COFACTOR, GROUP, N, PRIMES, REMAINDER


RECEIPT = Path(__file__).resolve().parents[1] / "data/degree-1229-quartic-class.json"
QUINTIC = [356, 75, -22, 27, 0, 1]
UNIT_NUMERATOR = [137485, -45039, 19852, -1020, 650]
CONTROL = 46703
CONTROL_PRIME = 46595798581
WIDTH = 2**18


def phi5(n):
    return 1 + n + n**2 + n**3 + n**4


def class_certificate(gp, expected):
    divisors = [*PRIMES, COFACTOR, GROUP]
    fourth_powers = {pow(a, 4, N) for a in range(1, N)}
    period = sum(1 << a for a in fourth_powers)
    if len(fourth_powers) != 307 or REMAINDER or gcd(GROUP, 2*97*307*N) != 1:
        raise ArithmeticError("invalid period or factorization")
    cyclotomic = fmpz_poly([1]*N)
    eta = fmpz_poly([int(i in fourth_powers) for i in range(N)])
    value = fmpz_poly([1])
    for coefficient in (1, 154, -5300, 28243):
        value = (value*eta + coefficient) % cyclotomic
    if value:
        raise ArithmeticError("the exact period fails its quartic equation")
    if (period**4 + period**3 + 154*period**2 - 5300*period + 28243) % GROUP:
        raise ArithmeticError("the fourth-power period is not the specified modular root")
    roots = [period % d for d in divisors]
    program = f"""
Y=subst(polsubcyclo({N},4),x,y); B=bnfinit(Y);
print([Y==y^4+y^3+154*y^2-5300*y+28243,bnfcertify(B),B.cyc==[75],B.index==307,B.disc=={N}^3]);
D={divisors}; T={roots}; ids=vector(#D,j,idealhnf(B,D[j],Mod(y-T[j],Y)));
print(vector(#D,j,idealnorm(B,ids[j])==D[j]));
print(vector(#D,j,bnfisprincipal(B,ids[j],0)[1]));
F=Polrev({list(QUINTIC)}); U=Mod(Polrev({list(UNIT_NUMERATOR)})/97,F);
print([polisirreducible(F),polgalois(F)[1]==20,nfdisc(F)=={N}^3,poldisc(F)==388^2*{N}^3,denominator(charpoly(U))==1,nfeltnorm(nfinit(F),U)==1]);
H=bnrclassfield(bnrinit(B,1,1),Mat(5),2);
print([poldegree(H)==20,type(nfisincl(F,H,1))=="t_POL"]);
"""
    result = subprocess.run([gp, "-fq", "-s", "512M"], input=program, text=True,
                            capture_output=True, check=True)
    if result.stderr.strip():
        raise ArithmeticError(result.stderr.strip())
    invariants, norms, classes, field, inclusion = map(ast.literal_eval, result.stdout.splitlines())
    if (invariants != [1]*5 or norms != [1]*6 or field != [1]*6 or inclusion != [1, 1]):
        raise ArithmeticError("PARI field, ideal, or class-field verification failed")
    # Different PARI versions may choose a different generator of the same cyclic group.
    if not any(gcd(k, 75) == 1 and [(k*a) % 75 for a in expected] == classes
               for k in range(1, 75)):
        raise ArithmeticError(f"inconsistent ideal classes {classes}")
    if 75 // gcd(classes[-2], 75) != 25 or classes[-2] % 5 == 0:
        raise ArithmeticError("wrong cofactor ideal class")
    print(f"Certified Cl(K) = Z/75, classes {classes}, and the quintic subfield.")


def check_controls():
    for prime, expected in zip(PRIMES, [(5,), (5,), (5,), (1, 1, 1, 1, 1)], strict=True):
        ring = fmpz_mod_poly_ctx(prime)
        _, factors = ring(QUINTIC).factor()
        degrees = sorted(poly.degree() for poly, e in factors for _ in range(e))
        if degrees != list(expected):
            raise ArithmeticError(f"wrong splitting type at {prime}")
    ring = fmpz_mod_poly_ctx(CONTROL)
    field = ring(QUINTIC)
    unit = ring(UNIT_NUMERATOR) / 97
    if not all(fmpz(p).is_prime() for p in (4751, 21491, CONTROL_PRIME)):
        raise ArithmeticError("the control factorization contains a composite")
    if phi5(CONTROL) != 4751*21491*CONTROL_PRIME or not CONTROL_PRIME <= WIDTH**2:
        raise ArithmeticError("wrong control factorization or range")
    if unit.pow_mod(phi5(CONTROL), field) != 1 or unit.pow_mod(4751*21491, field) == 1:
        raise ArithmeticError("control unit lacks the required order")


def power_traces(element, field, ring, count):
    """Trace powers in the rank-five quotient, including the trace of one."""
    mod = fmpz(int(ring.modulus()))
    deg = field.degree()
    defining = [fmpz(int(field[deg-i])) for i in range(deg+1)]
    basis = [fmpz(deg)]
    for k in range(1, deg):
        basis.append(-(k*defining[k] + sum(defining[j]*basis[k-j] for j in range(1, k))) % mod)

    def trace(value):
        return sum(basis[j]*fmpz(int(value[j])) for j in range(deg)) % mod

    values = [fmpz(deg)]
    coeff = [fmpz(1)]
    power = ring(1)
    for k in range(1, deg+1):
        power = power.mul_mod(element, field)
        values.append(trace(power))
        coeff.append(-sum(coeff[j]*values[k-j] for j in range(k))*pow(fmpz(k), -1, mod) % mod)
    for k in range(deg+1, count):
        values.append(-sum(coeff[j]*values[k-j] for j in range(1, deg+1)) % mod)
    for j in (0, 1, 2, 7, 81):
        if j < count and values[j] != trace(element.pow_mod(j, field)):
            raise ArithmeticError(f"inconsistent trace at index {j}")
    return values[:count]


def torus_product(modulus):
    ring = fmpz_mod_poly_ctx(modulus)
    field = ring(QUINTIC)
    unit = ring(UNIT_NUMERATOR) / 97
    big, small = phi5(modulus), phi5(2**73)
    primes = (p for p in prime_interval(2, 10**6) if p % 5 == 1)
    exponent = 5*balanced_product(maximal_power(p, big if p <= 50000 else small) for p in primes)
    if exponent.bit_length() != 10045878:
        raise ArithmeticError("stage-one exponent length changed")
    residual = unit.pow_mod(fmpz(int(exponent)), field)
    if gcd(modulus, *(int(v) for v in (residual-1).coeffs())) != 1:
        raise ArithmeticError("unexpected stage-one factor")
    babies = power_traces(residual, field, ring, WIDTH)
    giants = power_traces(residual.pow_mod(WIDTH, field), field, ring, WIDTH+1)[1:]
    factors = [ring([-v, 1]) for v in babies]
    while len(factors) > 1:
        factors = [factors[i]*factors[i+1] for i in range(0, len(factors), 2)]
    product = fmpz(1)
    for value in factors[0].multipoint_evaluate(giants):
        product = product*fmpz(int(value)) % modulus
    return int(product)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp", help="PARI/GP executable")
    parser.add_argument("--torus", action="store_true", help="recompute the 2^36 trace product")
    args = parser.parse_args()
    receipt = json.loads(RECEIPT.read_text())
    class_certificate(args.gp, receipt["classes"])
    check_controls()
    modulus = COFACTOR*CONTROL
    product = int(receipt["trace_product"])
    if not 0 <= product < modulus or gcd(product, modulus) != CONTROL:
        raise ArithmeticError("incorrect trace-product gcd")
    if args.torus and torus_product(modulus) != product:
        raise ArithmeticError("the full trace-product replay differs from the receipt")
    print("All four splitting controls and the cofactor trace-product gcd passed.")
    if args.torus:
        print("Recomputed the complete trace product through 2^36.")


if __name__ == "__main__":
    main()
