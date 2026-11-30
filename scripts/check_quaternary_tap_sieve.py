"""Replay local exclusions and simultaneous primitive factors in four binary norm supports.

Run with python-flint 0.9.0. The degree-2b output is handled by sparse modular evaluation.
"""
import argparse
import subprocess
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

from flint import fmpz, nmod_poly

from check_quaternary_trinomial_circle_construction import OMEGA, U, supports
from check_three_point_seed_orders import irreducible

X = nmod_poly([0, 1], 2)


def prime_divisors(n):
    return [int(p) for p, _ in fmpz(n).factor()]


def has_order(x, n, modulus):
    return x.pow_mod(n, modulus) == 1 and all(
        x.pow_mod(n // p, modulus) != 1 for p in prime_divisors(n))


def field_generator(degree):
    order = (1 << degree) - 1
    for mask in range((1 << degree) + 1, 1 << (degree + 1), 2):
        modulus = nmod_poly([(mask >> j) & 1 for j in range(degree + 1)], 2)
        if irreducible(modulus) and has_order(X, order, modulus):
            return modulus
    raise ArithmeticError("primitive field modulus missing")


def log_in_group(y, z, order, modulus):
    step = isqrt(order) + 1
    powers = {}
    value = nmod_poly([1], 2)
    for j in range(step):
        powers[tuple(map(int, value))] = j
        value = value * y % modulus
    back = y.pow_mod((-step) % order, modulus)
    for j in range(step):
        baby = powers.get(tuple(map(int, z)))
        if baby is not None:
            return (j * step + baby) % order
        z = z * back % modulus
    raise ArithmeticError("element missing from certified group")


def tap_residue(b, d):
    modulus = field_generator(2 * d)
    group = (4**d - 1) // 3
    omega = X.pow_mod(group, modulus)
    for i in range(1, group):
        if gcd(i, group) != 1:
            continue
        y = X.pow_mod(3 * i, modulus)
        z = y.pow_mod(b, modulus)
        translated = (1 + z) * omega**2 % modulus
        if has_order(translated, group, modulus):
            assert has_order(y, group, modulus)
            assert has_order(z, group // gcd(group, b), modulus)
            residue = log_in_group(y, translated, group, modulus)
            assert gcd(residue, group) == 1 and y.pow_mod(residue, modulus) == translated
            return modulus, omega, y, residue, group
    raise ArithmeticError("no translated generator found")


def merge(a, m, r, n):
    assert gcd(m, n) == 1
    return (a + m * ((r - a) * pow(m, -1, n) % n)) % (m*n), m*n


def local_moduli(bound):
    L = lcm(*(4**d - 1 for d in range(1, bound + 1)))
    bad = three = 1
    for p, e in fmpz(L).factor():
        p, e = int(p), int(e)
        order = 1
        while pow(2, order, p) != 1:
            order += 1
        if order % 4 != 2:
            bad *= p**e
        if p == 3:
            three = 3**e
    return bad, three


def evaluate(row, value, modulus):
    result = nmod_poly([], 2)
    for e in row:
        result += value.pow_mod(e, modulus)
    return result % modulus


def check_local(rows, bound):
    for d in range(1, 2 * bound + 1):
        split = X**(1 << d) + X
        for row in rows:
            assert evaluate(row, X, split).gcd(split) == 1


def mask_of(f):
    return sum(int(c) << j for j, c in enumerate(f))


def binary_orbit(value, modulus, degree):
    orbit = set()
    for _ in range(degree):
        orbit.add(tuple(map(int, value)))
        value = value**2 % modulus
    return orbit


def local_density(backend):
    maximal = (7, 8, 9, 10, 11, 12, 13)
    orders = [4**d - 1 for d in maximal]
    separator = lcm(*(gcd(m, n) for j, m in enumerate(orders) for n in orders[:j]))
    assert separator == 5355
    laws = []
    probes = list(range(-124, 129, 3))
    assert all(v % 3 == 2 for v in probes)
    for d in (1, 2, 3, 4, *maximal):
        f = field_generator(2*d)
        n = 4**d - 1
        common = gcd(n, separator)
        command = [backend, str(d), hex(mask_of(f)), str(separator), *map(str, probes)]
        raw = list(map(int, subprocess.check_output(command, text=True).split()))
        counts, flags = raw[:common], raw[common:]
        assert len(flags) == len(probes)
        for v, survived in zip(probes, flags):
            poly = (U + OMEGA*U**v + 1 if v > 0 else U**(-v+1) + U**(-v) + OMEGA)
            gcd_degree = poly.gcd(U.pow_mod(4**d, poly) - U).degree()
            assert survived == (gcd_degree == 0)
        assert len(counts) == common and all(0 <= v <= n//common for v in counts)
        if d <= 4:
            # Direct field addition and powering, with no discrete-log congruences.
            powers = [X.pow_mod(i, f) for i in range(n)]
            omega = powers[n//3]
            direct = [0]*common
            for v in range(2, n, 3):
                if not any((y + omega*powers[(i*v) % n] + 1) % f == 0
                           for i, y in enumerate(powers)):
                    direct[v % common] += 1
            assert direct == counts
            if d == 2:
                assert [i for i,v in enumerate(direct) if v] == [5, 11]
        else:
            laws.append(counts)
    modulus = lcm(*orders)
    surviving = sum(prod(law[r % len(law)] for law in laws) for r in range(2, separator, 3))
    assert (surviving, modulus//3) == (5736004352844290219945321034626160,
                                      71401451983065995414482147775911425)
    fraction = Fraction(surviving, modulus//3)
    print(f"all relative degrees through 13: {surviving} / {modulus//3}, "
          f"fraction {fraction} = {float(fraction):.10f}")


def binary_classes(n, fixed):
    degrees = (5, 7, 11)
    factors = []
    tap, step = 0, 1
    for d in degrees:
        modulus = field_generator(d)
        group = (1 << d) - 1
        part = gcd(n, group)
        for i in range(1, group):
            if gcd(i, group) != 1:
                continue
            t = X.pow_mod(i, modulus)
            z = (1+t)*(1+t**3) % modulus if fixed else 1+t
            if has_order(z, group//part, modulus):
                exponent = log_in_group(X, z, group, modulus)
                assert exponent % part == 0
                reduced = group // part
                first = (exponent//part) * pow(n//part, -1, reduced) % reduced
                j = next(j for j in range(first, group, reduced) if gcd(j, group) == 1)
                residue = i * pow(j, -1, group) % group
                y = X.pow_mod(j, modulus)
                assert has_order(y, group, modulus) and y.pow_mod(n, modulus) == z
                tap, step = merge(tap, step, residue, group)
                factors.append((y, modulus))
                break
        else:
            raise ArithmeticError("missing rational-function prescription")
    return tap, step, factors


def check_all_degrees():
    for n in (23*((1 << 44)+3), 2*23*((1 << 44)+3)):
        for fixed in (False, True):
            a, m, factors = binary_classes(n, fixed)
            if not fixed:
                local = lcm(*(2**j-1 for j in range(1,5)))
                a, m = merge(a, m, 0, local)
            a, h = merge(a, m, 1 - n % 2, 2)
            low = n//6 + 1 if fixed else n//3 + 1
            a += max(0, low-a+h-1)//h*h
            if fixed:
                while gcd(n, a) != 1:
                    a += h
                assert 6*a > n > 5*a
                rows = [(0, a, 3*a, 4*a, n)]
            else:
                assert 3*a > n > 2*a and 4*h < n
                rows = [(0,a,n)]
                for s in (1,2,3,7):
                    if gcd(s,n) == 1:
                        rows.append((0, 2*s, 2*s+h, a, n))
                assert len(rows) > 1
                check_local(rows, 2)
            for row in rows:
                if len(row) == 5:
                    assert gcd(*row) == 1
                for y, f in factors:
                    assert evaluate(row,y,f) == 0
            print(f"n={n}, {'fixed taps' if fixed else 'shared trinomial factors'}, "
                  f"a={a}, primitive degrees 5,7,11 in {len(rows)} polynomial(s)")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--classes", help="compiled quaternary_tap_local_classes.cpp")
    args = cli.parse_args()
    b = 23 * (2**60 + 3)
    relative_degrees = (5, 7, 11)
    bound = 4
    bad, three = local_moduli(bound)
    assert (bad, three) == (595, 9)
    a, modulus = merge(0, bad, 2*b, three)
    fields = []
    for d in relative_degrees:
        f, omega, y, residue, order = tap_residue(b, d)
        a, modulus = merge(a, modulus, residue, order)
        fields.append((d, f, omega, y, residue, order))
    a += max(0, (b+3)//4 - a + modulus-1) // modulus * modulus
    while gcd(a, b) != 1:
        a += modulus
    assert b <= 4*a < 2*b and (a+b) % 3 == 0
    rows = supports(a, b)
    assert len({tuple(row) for row in rows}) == 4 and all(len(row) == 5 for row in rows)
    check_local(rows, bound)
    for d, f, omega, y, residue, order in fields:
        assert (y.pow_mod(b, f) + omega*y.pow_mod(a, f) + 1) % f == 0
        alpha = omega*y % f
        beta = omega**2*y % f
        candidates = (alpha, beta, alpha.pow_mod(3*order - 1, f),
                       beta.pow_mod(3*order - 1, f))
        assert all(has_order(x, 3*order, f) for x in candidates)
        orbits = [binary_orbit(x, f, 2*d) for x in candidates]
        assert len(set.union(*orbits)) == 8*d
        incidences = [[i for i,x in enumerate(candidates) if evaluate(row, x, f) == 0]
                      for row in rows]
        assert sorted(incidences) == [[0], [1], [2], [3]]
        print(f"d={d}, gcd(b,K)={gcd(b, order)}, tap mod K={residue}, "
              f"primitive factors of all four polynomials have degree {2*d}")
    print(f"a={a}, b={b}, no binary factor of degree 1 through {2*bound}")
    # Check more than one tap class at each cutoff against every small binary place.
    for B in range(1, 6):
        bad, three = local_moduli(B)
        prime = 1000000007
        t, step = merge(0, bad, 2*prime, three)
        for a0 in (t, t+step):
            assert 0 < a0 < prime and gcd(a0,prime) == 1
            check_local(supports(a0,prime), B)
    print("Ten additional prime-degree tap classes passed every local check.")
    parity_cases = 0
    for small_b in range(17, 100, 2):
        if small_b % 3 == 0:
            continue
        for small_a in range(small_b//4 + 1, (small_b+1)//2):
            if gcd(small_a, small_b) != 1 or (small_a+small_b) % 3:
                continue
            roles = (1 + OMEGA*U**small_a + U**small_b).factor()[1]
            degrees = sorted(2*f.degree() for f,m in roles)
            assert len(roles) % 2 and all(m == 1 for _,m in roles)
            for row in supports(small_a, small_b):
                p = sum((X**i for i in row), 0*X)
                binary = p.factor()[1]
                assert all(m == 1 for _,m in binary)
                assert sorted(f.degree() for f,m in binary) == degrees
            parity_cases += 1
    print(f"{parity_cases} quaternary factor counts and all four binary degree profiles checked.")
    check_all_degrees()
    if args.classes:
        local_density(args.classes)


if __name__ == "__main__":
    main()
