"""Verify the degree-1230 primitive examples and the numerical density bounds."""
import json
from math import log, log2, prod

from flint import arb, ctx, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_factor_base import DATA, irreducible, polynomial
from check_product_range import prime_index_powers, verify_primitive_modulus


def check_majority_bounds():
    ctx.prec = 100
    log_two = arb(2).log()
    gamma = arb(3).log()/log_two

    def entropy(t):
        return -(t*t.log()+(1-t)*(1-t).log())/log_two

    lo, hi = arb("0.57534438683665"), arb("0.57534438683667")
    if not lo < (gamma-1)*entropy(lo) or not hi > (gamma-1)*entropy(hi):
        raise ArithmeticError("failed to bracket the optimized threshold")
    theta = arb("0.57534438683666 +/- 0.000000000000011")
    exponent = theta+entropy(theta)
    for c, target in (("0.95", "0.5025"), ("1", "0.5558")):
        b = arb(c)/exponent
        a, s = 1-b, 2*b-1
        count = 256
        vgrid = [b/2+(a-b/2)*i/count for i in range(count+1)]
        wgrid = [s+(a-s)*i/count for i in range(count+1)]
        widths = [(wgrid[i+1]/wgrid[i]).log() for i in range(count)]
        upper = arb(0)
        for v, vh in zip(vgrid, vgrid[1:]):
            row = arb(0)
            for w, wh, width in zip(wgrid, wgrid[1:], widths):
                if vh < w or vh+wh < b:
                    continue
                top = 1-v-w
                if not top < a:
                    top = a
                if top <= v:
                    continue
                row += width*(top/v).log().abs_upper()
            upper += (vh/v).log()*row
        bound = 1+b.log()-upper
        if not bound > arb(target):
            raise ArithmeticError(f"grid did not certify {target}: {bound}")
        print(f"Optimized c={c}: verified lower density above {target}.")


def check_plane_weights(f, omega):
    """Recover all absolute minimal polynomials by taking coefficient norms from F_8."""
    constants = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 1, 0, 1]))
    ring = fq_default_poly_ctx(constants)
    w = constants.gen()
    if (omega**3 + omega + 1) % f != 0:
        raise ArithmeticError("unexpected coordinate for F_8")
    binary_f = ring(list(map(int, f.coeffs())))
    binary_omega = ring(list(map(int, omega.coeffs())))
    # This embedding selects the relative factor containing the specified root x.
    relative = binary_f.gcd(binary_omega - ring([w]))
    if relative.degree() != 410:
        raise ArithmeticError("incorrect relative minimal polynomial")
    zero, one = constants.zero(), constants.one()
    scalars = [w**i for i in range(7)]
    weights = []
    for a in scalars:
        for b in [zero, *scalars]:
            affine = (ring.gen() + ring([b])) * a.inverse()
            p = relative.compose(affine) * a**410
            conjugate = ring([v**2 for v in p.coeffs()])
            last = ring([v**4 for v in p.coeffs()])
            absolute = p * conjugate * last
            coefficients = absolute.coeffs()
            if absolute.degree() != 1230 or any(v != zero and v != one for v in coefficients):
                raise ArithmeticError("invalid absolute polynomial")
            if a == one and b == zero and absolute != binary_f:
                raise ArithmeticError("binary modulus mismatch")
            weights.append(sum(v != zero for v in coefficients))
    if weights[:2] != [5, 189] or (min(weights[2:]), max(weights[2:])) != (575, 649):
        raise ArithmeticError("unexpected affine-orbit weights")


def check_pentanomial_space(x, factors):
    f = x**1230+x**572+x**501+x**71+1
    if not irreducible(f):
        raise ArithmeticError("reducible pentanomial")
    order = (1<<1230)-1
    omega = x.pow_mod(order//7, f)
    if omega == 1 or omega.pow_mod(7, f) != 1:
        raise ArithmeticError("invalid F_8 generator")
    if factors.count(7) != 1 or order % 7 or order % 49 == 0:
        raise ArithmeticError("incorrect seven-adic valuation")
    scalars = [omega.pow_mod(i, f) for i in range(7)]
    constants = [polynomial(0), *scalars]
    primes = sorted(set(factors))
    if any((order // p) % 7 for p in primes if p != 7):
        raise ArithmeticError("a scalar can change an additional prime index")

    # Parametrize as a(x+c), where c ranges over the eight field constants.
    seventh_scalar_powers = [a.pow_mod((order // 7) % 7, f) for a in scalars]
    for c in constants:
        powers = dict(prime_index_powers(x + c, order, primes, f))
        if any(value == 1 for value in powers.values()):
            raise ArithmeticError("nonprimitive translate")
        good = [(a * powers[7]) % f != 1 for a in seventh_scalar_powers]
        if sum(good) != 6 or not (good[0] and good[2]):
            raise ArithmeticError("incorrect primitive-scalar count")

    # Frobenius permutes the constants. A conjugacy between two members
    # ax+b would therefore send x to another member of the same set.
    def key(value):
        return bytes(map(int, value.coeffs()))

    plane = {key((a*x+b) % f) for a in scalars for b in constants}
    if len(plane) != 56:
        raise ArithmeticError("affine values coincide")
    conj = x
    for _ in range(1, 1230):
        conj = conj**2 % f
        if key(conj) in plane:
            raise ArithmeticError("two affine values are binary conjugates")
    if conj**2 % f != x:
        raise ArithmeticError("incorrect Frobenius period")
    check_plane_weights(f, omega)
    print("Degree 1230 pentanomial (71,501,572): 48 primitive orbits among 56 distinct orbits.")
    print("All 16 affine-space members are primitive; x alone has weight 5, x+1 has weight 189.")


def main():
    x = polynomial(2)
    h = x**15 + x**2
    outer = x**82 + x**24 + x**11 + x + 1
    f = outer(h)
    factors = json.loads((DATA / "mersenne-1230-1280-factors.json").read_text())["1230"]
    if (prod(factors) != (1 << 1230)-1 or not all(fmpz(p).is_prime() for p in set(factors))
            or f.degree() != 1230 or sum(map(int, f.coeffs())) != 19 or not irreducible(f)):
        raise ArithmeticError("invalid primitive pair inputs")
    verify_primitive_modulus(f, factors)
    verify_primitive_modulus(f(x+1), factors)
    print("Degree 1230 has a 19-term polynomial whose root and translate have order 2^1230-1.")

    check_pentanomial_space(x, factors)
    check_majority_bounds()
    for c, lower, mode in ((0.80, 0.0188, "prime"), (0.90, 0.2527, "prime"),
                           (0.98, 0.5010, "balanced"), (1.0, 0.5327, "balanced")):
        b = c/log2(3)
        a = 1-b
        if mode == "balanced":
            bound = 1+log(b)-log(a/(1-2*a))**3/6
        else:
            # The decreasing integrand makes the left endpoint sum an upper bound.
            count = 65536
            step = (b-a)/count
            points = (a+j*step for j in range(count))
            upper = step*sum(log((1-u)/a)/u for u in points)
            bound = log(b/a)-upper/2
        if bound <= lower:
            raise ArithmeticError(f"density bound {bound} below {lower}")
        print(f"c={c:.2f}: lower density exceeds {lower:.4%}.")


if __name__ == "__main__":
    main()
