"""Replay minimal sparse multipliers using the C++ backend supplied as the argument."""
import argparse
import hashlib
import json
from math import prod
from pathlib import Path
import subprocess

from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_frobenius_height import read_supports
from check_degree_1229 import N, check_known_order
from check_factor_base import DATA, modulus, polynomial


def check(backend, payload, q, limit):
    result = subprocess.run([backend, str(q), str(limit)], input=payload,
                            capture_output=True, text=True, check=True)
    lines = result.stdout.splitlines()
    if not lines or lines.pop() != "TOTAL 319583":
        raise ArithmeticError("incomplete support census")
    rows = sorted(set(lines))
    for line in rows:
        a, b, c, residue, *shifts = map(int, line.split())
        if not (shifts == sorted(set(shifts)) and shifts[0] == 0 and len(shifts) <= limit):
            raise ArithmeticError("incorrect multiplier")
        product = 0
        for shift in shifts:
            for exponent in (0, a, b, c, N):
                product ^= 1 << (shift + exponent)
        occupied = {i % q for i in range(product.bit_length()) if product >> i & 1}
        if occupied != ({0} if residue == -1 else {0, residue}) or (residue != -1 and residue % 2 != 1):
            raise ArithmeticError("incorrect product residues")
    if q == 4:
        digest = hashlib.sha256(('\n'.join(rows) + '\n').encode()).hexdigest()
        if len(rows) != 72 or digest != "41f73d7bfcd2d25b4b7566864ace9ee29cce39571f770055078b720dda3b7093":
            raise ArithmeticError("unexpected extremal multipliers modulo four")
    elif q == 8:
        if rows != ["350 525 529 1 0 350 525 700 704 879 1404 1579"]:
            raise ArithmeticError("unexpected extremal multiplier modulo eight")
    elif rows:
        raise ArithmeticError(f"unexpected solution modulo {q}")
    print(f"Modulo {q} through weight {limit}, {len(rows)} distinct witnesses.")


def check_identity():
    f = modulus(N, (350, 525, 529))
    x = polynomial(2)
    d = polynomial(sum(1 << t for t in (0, 350, 525, 700, 704, 879, 1404, 1579)))
    a = polynomial(sum(1 << t for t in (0, 88, 176, 263, 351)))
    b = polynomial(sum(1 << t for t in (66, 153, 154, 241, 329)))
    if d*f != a(x**8) + x*b(x**8) or a.gcd(b) != 1 or b(x**8) % f == 0:
        raise ArithmeticError("the rational Frobenius equation failed")
    if x.pow_mod(1 << N, f) != x or f(0) == 0 or f(1) == 0:
        raise ArithmeticError("the prime-degree Rabin test failed")
    check_known_order(f)


def check_primitive_specializations():
    x = fmpz_mod_poly_ctx(2).gen()
    cases = ((97, 572, 301, "mersenne-1230-1280-factors.json"),
             (223, 220, 401, "mersenne-odd-1537-1791.json"))
    for u, v, translated_weight, filename in cases:
        a, b = x**u, x**v
        f = 1 + a**2 + a**3 + b*(a**3 + a**7)
        d = 1 + a**2 + a**3 + a**4 + b*(a**4 + a**5 + a**8 + a**9)
        residues = {i % 8 for i, coeff in enumerate(d*f) if coeff}
        if residues != {0, 7*u % 8}:
            raise ArithmeticError("incorrect two-class specialization")
        n = 7*u + v
        order = (1 << n) - 1
        factors = json.loads((DATA / filename).read_text())[str(n)]
        if prod(factors) != order or not all(fmpz(p).is_prime() for p in set(factors)):
            raise ArithmeticError("incomplete factorization of the group order")
        for g, weight in ((f, 5), (f(x + 1), translated_weight)):
            if g.degree() != n or sum(map(int, g)) != weight or not g.is_irreducible():
                raise ArithmeticError("incorrect polynomial or reducible specialization")
            if any(x.pow_mod(order // p, g) == 1 for p in set(factors)):
                raise ArithmeticError("proper subgroup in a claimed primitive example")
        print(f"Degree {n}: primitive pentanomial and primitive translate of weight {translated_weight}.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--modulo32', action='store_true', help='include the longer weight-16 census')
    args = parser.parse_args()
    check_identity()
    check_primitive_specializations()
    payload = ''.join(f'{a} {b} {c}\n' for a, b, c in read_supports())
    for q, limit in ((4, 4), (8, 8), (16, 13)):
        check(args.backend.resolve(), payload, q, limit)
    if args.modulo32:
        check(args.backend.resolve(), payload, 32, 16)
