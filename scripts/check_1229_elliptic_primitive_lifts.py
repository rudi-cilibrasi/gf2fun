"""Check the elliptic trace-coordinate lifts, their Miller pairings and the uniform density bounds."""

from collections import Counter
from fractions import Fraction
from math import prod
from hashlib import sha256

from flint import fmpz_mod_poly_ctx, fq_default_ctx

from check_degree_1229 import COFACTOR, PRIMES


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    ac = a[0] * b[0]
    bd = a[1] * b[1]
    return ac + bd, (a[0] + a[1]) * (b[0] + b[1]) + ac


def sqr(a):
    b = a[1].square()
    return a[0].square() + b, b


def dickson(trace, exponent):
    """Evaluate a Dickson polynomial on a quadratic-field trace by binary doubling."""
    zero = (trace[0]*0, trace[1]*0)
    current, following = zero, trace
    for digit in bin(exponent)[2:]:
        odd = add(mul(current, following), trace)
        if digit == "1":
            current, following = odd, sqr(following)
        else:
            current, following = sqr(current), odd
    return current


def bar(a):
    return a[0] + a[1], a[1]


def inv(a):
    c = bar(a)
    norm = mul(a, c)
    if norm[1] != 0 or norm[0] == 0:
        raise ArithmeticError("invalid quadratic norm")
    z = 1 / norm[0]
    return c[0] * z, c[1] * z


def half_trace(a, n):
    value = a
    for _ in range((n - 1) // 2):
        value = value.square().square() + a
    return value


def point_with_abscissa(x, n):
    zero, one = x[1] * 0, x[1] ** 0
    rhs = add(mul(x, sqr(x)), (zero, one))
    if rhs[1].trace() != 0:
        return None
    b = half_trace(rhs[1], n)
    if (rhs[0] + b.square()).trace() != 0:
        b += 1
    y = (half_trace(rhs[0] + b.square(), n), b)
    if add(sqr(y), y) != rhs:
        raise ArithmeticError("invalid lift")
    return x, y


def lift(t, n):
    """Use the first s=t^(2^j) that gives a rational point with trace abscissa t."""
    s = t
    for j in range(n):
        point = point_with_abscissa((s, t), n)
        if point is not None:
            if add(point[0], bar(point[0])) != (t, t * 0):
                raise ArithmeticError("incorrect trace abscissa")
            return j, point
        s = s.square()
    raise ArithmeticError("no Frobenius choice gave a lift")


def tau(point):
    x, y = point
    return bar(x), add(bar(y), (x[0] * 0, x[0] ** 0))


def double(point):
    return tuple(sqr(sqr(c)) for c in point)


def point_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        return double(P) if y == v else None
    slope = mul(add(y, v), inv(add(x, u)))
    z = add(sqr(slope), add(x, u))
    w = add(add(mul(slope, add(x, z)), y), (x[0] ** 0, x[0] * 0))
    return z, w


def tangent(P, Q):
    x, y = P
    return add(add(Q[1], y), mul(sqr(x), add(x, Q[0])))


def miller(P, Q, n):
    """f_(2^n,P)(Q)/f_(2^n,Q)(P), whose normalized functions also serve m=2^n-1."""
    num = den = (P[0][0] ** 0, P[0][0] * 0)
    a, b = P, Q
    for _ in range(n):
        a2, b2 = double(a), double(b)
        num = mul(sqr(num), mul(tangent(a, Q), add(b2[0], P[0])))
        den = mul(sqr(den), mul(tangent(b, P), add(a2[0], Q[0])))
        a, b = a2, b2
    if a != P or b != Q:
        raise ArithmeticError("doubling did not close")
    value = mul(num, inv(den))
    if value[1] != 0 or value[0] == 0:
        raise ArithmeticError("the Weil pairing is outside the scalar group")
    return value[0]


def multiple(P, scalar):
    result = None
    for bit in bin(scalar)[2:]:
        if result is not None:
            result = double(result)
        if bit == "1":
            result = point_add(result, P)
    return result


def degree_nine_control():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 1, 1, 0, 1, 0, 0, 0, 0, 1]), var="t")
    t = field.gen()
    total = bases = 0
    for mask in range(512):
        s = field([(mask >> i) & 1 for i in range(9)])
        P = point_with_abscissa((s, t), 9)
        if P is None:
            continue
        # The second point with this abscissa is -P and gives the same determinant.
        total += 2
        a, b = multiple(P, 73), multiple(P, 7)
        if a is None or b is None:
            continue
        i = 27  # 27^2 = -1 mod 73
        eig = multiple(b, i)
        neg_eig = (eig[0], add(eig[1], (field.one(), field.zero())))
        if tau(b) in (eig, neg_eig):
            continue
        value = miller(P, tau(P), 9)
        if value ** 7 == 1 or value ** 73 == 1:
            raise ArithmeticError("Miller test contradicts the independent elliptic basis test")
        bases += 2
    return total, bases


def small_even_fibers(n):
    """Count bases directly on E(F_(2^(2n))) in the two exceptional small even fields."""
    q = 1 << n
    size = q * q
    order = size - 1
    modulus = {4: 0x11D, 8: 0x1100B}[n]
    powers, logs = [0] * (2 * order), [-1] * size
    z = 1
    for i in range(order):
        if logs[z] != -1:
            raise ArithmeticError("binary generator has short order")
        powers[i] = powers[i + order] = z
        logs[z] = i
        z <<= 1
        if z & size:
            z ^= modulus
    if z != 1:
        raise ArithmeticError("incorrect binary field")
    def multiply(u, v):
        return powers[logs[u] + logs[v]] if u and v else 0
    def power(u, k):
        return powers[k * logs[u] % order] if u else 0
    omega = powers[order // 3]
    fourth = [power(x, 4) for x in range(size)]
    conjugate = [power(x, q) for x in range(size)]
    roots = {power(y, 2) ^ y: y for y in range(size)}
    def plus(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x, y = P
        u, v = Q
        if x == u:
            return (fourth[x], fourth[y]) if y == v else None
        slope = multiply(y ^ v, powers[order - logs[x ^ u]])
        w = power(slope, 2) ^ x ^ u
        return w, multiply(slope, x ^ w) ^ y ^ 1
    def scalar(P, k):
        result = None
        for bit in bin(k)[2:]:
            result = plus(result, result)
            if bit == "1":
                result = plus(result, P)
        return result
    primes = (3, 5) if n == 4 else (3, 5, 17)
    all_counts = []
    for h in ((1, omega, omega ^ 1) if n == 4 else (1,)):
        def quarter(P):
            x, y = P
            return conjugate[x] ^ h, conjugate[y] ^ multiply(power(h, 2), conjugate[x]) ^ omega
        totals, bases = Counter(), Counter()
        for x in range(size):
            t = x ^ conjugate[x]
            if t in (0, 1, omega, omega ^ 1):
                continue
            y = roots.get(power(x, 3) ^ omega)
            if y is None:
                continue
            totals[t] += 2
            P = (x, y)
            if quarter(quarter(P)) != (x, y ^ 1):
                raise ArithmeticError("incorrect order-four operator")
            for p in primes:
                point = scalar(P, (q - 1) // p)
                if point is None:
                    break
                if p % 4 == 1:
                    i = next(i for i in range(1, p) if (i * i + 1) % p == 0)
                    a, b = scalar(point, i)
                    if quarter(point) in ((a, b), (a, b ^ 1)):
                        break
            else:
                bases[t] += 2
        if len(totals) != q - 4 or set(totals.values()) != {q}:
            raise ArithmeticError("an even-degree trace fiber has an incorrect size")
        all_counts.append({t: bases[t] for t in totals})
    if n == 4:
        if any(sorted(row[t] for row in all_counts) != [0, 16, 16] for t in all_counts[0]):
            raise ArithmeticError("incorrect degree-four exceptions")
    elif (min(all_counts[0].values()), max(all_counts[0].values())) != (96, 192):
        raise ArithmeticError("incorrect degree-eight basis counts")


def remaining_even_degrees():
    if 2**64 >= prod([3, 5, 13, 17, 29, 37])**3:
        raise ArithmeticError("the uniform Fourier constant must be smaller than eight")
    for n in range(6, 32, 2):
        if n == 8:
            continue
        q = 1 << n
        remainder = q - 1
        primes = []
        d = 3
        while d * d <= remainder:
            if remainder % d == 0:
                primes.append(d)
                while remainder % d == 0:
                    remainder //= d
            d += 2
        if remainder > 1:
            primes.append(remainder)
        s = sum(1 + (p % 4 == 1) for p in primes)
        if q + 1 > 2 * (1 << (n // 2)) * ((1 << s) - 1):
            continue
        bad = sum(Fraction(1, p*p) if p % 4 == 3 else Fraction(2, p) for p in primes)
        if (q + 1) * bad + 2 * s * (1 << (n // 2)) >= q:
            raise ArithmeticError(f"elementary bound failed in degree {n}")


def density():
    q = 1 << 1229
    B = 1 << 64
    if min(PRIMES[2:]) <= B or B ** 15 <= COFACTOR:
        raise ArithmeticError("prime-factor count or large known prime sizes changed")
    # The paper's local trial certificate supplies the strict lower bound B for each unknown prime.
    upper_product = (1 - Fraction(1, 36871**2)) * (1 - Fraction(1, 46703**2))
    lower_product = upper_product * (1 - Fraction(32, B))
    # Exact integer upper bound for 2^35/sqrt(q).
    error = Fraction(1, 1 << (614 - 35))
    low, high = Fraction(999999998805950074, 10**18), Fraction(999999998805950077, 10**18)
    if not low < lower_product - error or not upper_product * Fraction(q + 1, q) + error < high:
        raise ArithmeticError("the claimed uniform interval is too narrow")


def example(n, taps, primes, missing):
    modulus = fmpz_mod_poly_ctx(2)([int(i in (0, n, *taps)) for i in range(n + 1)])
    if not modulus.is_irreducible():
        raise ArithmeticError("reducible example polynomial")
    field = fq_default_ctx(modulus=modulus, var="t")
    t = field.gen()
    order = (1 << n) - 1
    if [p for p in primes if t ** (order // p) == 1] != missing:
        raise ArithmeticError("wrong known component of the trace coordinate")
    j, point = lift(t, n)
    conjugate = tau(point)
    sum_point = point_add(point, conjugate)
    if sum_point is None or sum_point[0][1] * t.square() != 1:
        raise ArithmeticError("the inverse-square identity failed")
    value = miller(point, conjugate, n)
    if any(value ** (order // p) == 1 for p in primes):
        raise ArithmeticError("the pairing lost a tested prime component")
    mask = sum(int(z) << i for i, z in enumerate(value.to_list()))
    digest = sha256(mask.to_bytes((n + 7) // 8, "little")).hexdigest()
    return j, mask, digest


def main():
    density()
    remaining_even_degrees()
    for n in (4, 8):
        small_even_fibers(n)
    total, bases = degree_nine_control()
    if (total, bases) != (512, 496):
        raise ArithmeticError("incorrect imprimitive degree-nine control count")
    print(f"Degree 9: {bases} of {total} lifts give bases.")
    small_j, small_value, _ = example(9, (1, 2, 4), (7, 73), [7])
    if (small_j, small_value) != (1, 0x10D):
        raise ArithmeticError("incorrect primitive pairing above the order-73 example")
    print(f"Degree 9: order-73 trace, j={small_j}, primitive pairing {small_value:#x}.")
    for taps, missing, expected in (
        ((2, 6, 15), [], (16, "d4e8c6374a04a6e110d43d2feaa4ff7d374b977890332d044ff059b8eacc24a9")),
        ((32, 338, 1050), [46703], (15, "e835175093e638c7d462cebc1c94cb9cdd5c7a97d17091afe509ff16d967447e")),
    ):
        j, _, digest = example(1229, taps, PRIMES, missing)
        if (j, digest) != expected:
            raise ArithmeticError("incorrect canonical lift or pairing")
        print(f"{taps}: j={j}, pairing passes all four prime tests, SHA256 {digest}", flush=True)


if __name__ == "__main__":
    main()
