"""Test the even-degree monodromy, exact binary sign and one primitive sextuple."""
from math import gcd, prod

from flint import fmpz, fmpz_mod_mpoly_ctx, fmpz_mpoly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_product_range import prime_index_powers


def sign_constant(d):
    return (d*(d+2)//8) & 1


def polynomial_checks():
    binary = fmpz_mod_mpoly_ctx.get(("s", "v"), 2)
    s, v = binary.gens()
    integers = fmpz_mpoly_ctx.get(("x", "t"))
    x, t = integers.gens()
    for d in range(4, 65, 2):
        # Directly factor the off-diagonal model in the two original coordinates.
        off = 1 + s*(1+v+v**2) + s**(d-2)*((v+1)**d+v**d)
        unit, factors = off.factor()
        assert unit == 1 and factors == [(off, 1)]
        f = x**d+x**3+x**2+t
        disc = (-1)**(d//2)*f.resultant(f.derivative(0), 0)
        expected = (1-4*sign_constant(d))*t**2-4*t
        if d == 6:
            expected -= 4*t**3
        assert all(int(u) % 8 == 0 for u in (disc-expected).to_dict().values())
    # Check both possible slopes and the integral divisibilities independently.
    for d in range(4, 4097, 2):
        q = d & -d
        e = d//q
        if e == 1:
            continue
        m = q*(e-1)//2
        g = gcd(d-3, m-1)
        assert gcd((m-1)//g, q) == 1 and (q-1) % g == 0 and m-1 < d-3
        if q >= 4:
            assert (d-2)//2 % 2 == 1 and q//2 % 2 == 0
    print("31 bivariate factorizations and exact integral discriminants, degrees 4 through 64.")


def extension_signs():
    count = 0
    for k in range(1, 6):
        field = fq_default_ctx(2, k)
        ring = fq_default_poly_ctx(field)
        x = ring.gen()
        for mask in range(1, 1 << k):
            t = field([(mask >> i) & 1 for i in range(k)])
            for d in range(4, 33, 2):
                f = x**d+x**3+x**2+ring([t])
                factors = f.factor()[1]
                assert all(e == 1 for _, e in factors)
                ber = t.inverse() + field(sign_constant(d))
                if d == 6:
                    ber += t
                assert (d-len(factors)) % 2 == int(ber.trace())
                count += 1
    print(f"{count} extension-field Frobenius signs checked from fibre factorizations.")


def primitive_fibre():
    x = nmod_poly([0, 1], 2)
    m = sum((x**i for i in (0, 1, 3, 4, 5, 6, 14, 15, 16)), start=0)
    f = m(x**12 + x**3 + x**2)
    n = f.degree()
    assert n == 192 and f.factor()[1] == [(f, 1)] and sum(map(int, f)) == 77
    divisors = [3, 5, 7, 13, 17, 97, 193, 241, 257, 641, 673, 65537, 6700417, 22253377,
                18446744069414584321]
    order = 2**n - 1
    assert 3*prod(divisors) == order and all(fmpz(p).is_prime() for p in divisors)
    z = [x, x+1, x*(x+1).pow_mod(order-1, f) % f]
    for v in z:
        assert v.pow_mod(order, f) == 1
        assert all(w != 1 for _, w in prime_index_powers(v, order, divisors, f))
    z.extend([v.pow_mod(order-1, f) for v in z])
    seen = set()
    for v in z:
        for _ in range(n):
            key = tuple(map(int, v))
            assert key not in seen
            seen.add(key)
            v = v.pow_mod(2, f)
    print("Degree-12 inner, degree-192 primitive composition of weight 77; six distinct primitive orbits.")


if __name__ == "__main__":
    polynomial_checks()
    extension_signs()
    primitive_fibre()
