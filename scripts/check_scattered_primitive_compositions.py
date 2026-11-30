"""Finite checks for scattered-coefficient-primitive-compositions.tex."""

from fractions import Fraction

from flint import arb, ctx, fq_default_ctx, fq_default_poly_ctx


def parity(mask):
    return mask.bit_count() & 1


def remainder(dividend, modulus):
    degree = modulus.bit_length() - 1
    while dividend.bit_length() > degree:
        dividend ^= modulus << (dividend.bit_length() - 1 - degree)
    return dividend


def check_phases():
    phases = comparisons = 0
    for k in range(1, 10):
        half = k // 2
        for phase in range(1 << k):
            # Coefficient at Y^(-j-1) in Q alpha equals parity(Q & (phase >> j)).
            modulus = next(
                q for q in range(1, 1 << (half + 1))
                if all(not parity(q & (phase >> j)) for j in range(half))
            )
            degree = modulus.bit_length() - 1
            leading = k - half - degree
            residues = {}
            for m in range(1 << k, 2 << k):
                # Check all polynomials, even those on which the finite
                # multiplicative character expansion would delete a nonunit.
                key = remainder(m, modulus), m >> (k - leading)
                value = parity(m & phase)
                if residues.setdefault(key, value) != value:
                    raise ArithmeticError(f"phase did not factor for {(k, phase, m)}")
                comparisons += 1
            phases += 1
    return phases, comparisons


def check_signs():
    cases = corrections = 0
    for k in range(1, 8):
        field = fq_default_ctx(2, k)
        ring = fq_default_poly_ctx(field)
        x = ring.gen()
        degrees = range(3, 16, 2)
        for mask in range(1, 1 << k):
            t = field([(mask >> j) & 1 for j in range(k)])
            t_poly = ring([t])
            conjugate = t
            characteristic = ring.one()
            for _ in range(k):
                characteristic *= x + ring([conjugate])
                conjugate *= conjugate
            mc = characteristic.coeffs()
            if any(c != 0 and c != 1 for c in mc) or mc[0] != 1:
                raise ArithmeticError("invalid binary characteristic polynomial")
            binary = sum((c == 1) << j for j, c in enumerate(mc))

            for d in degrees:
                sign_d = (-1) ** ((d - 1) // 2)
                delta = 1 - sign_d * d**d
                if delta % 4:
                    raise ArithmeticError("nonintegral discriminant correction")
                constant = (delta // 4) % 2
                correction = (k * constant) % 2
                expected = int((t.inverse()**(d - 2)).trace()) ^ correction
                factors = (x**d + x**2 + t_poly).factor()[1]
                if any(e != 1 for _, e in factors):
                    raise ArithmeticError("inseparable control fibre")
                actual = (d - len(factors)) % 2
                if actual != expected:
                    raise ArithmeticError(f"incorrect sign at {(k, d, mask)}")

                if d - 2 < k and binary % (1 << (d - 1)) == 1 + (correction << (d - 2)):
                    if actual:
                        raise ArithmeticError("low coefficient sign control failed")
                    corrections += correction
                cases += 1
    if not corrections:
        raise ArithmeticError("missing a nonzero low-bit correction control")
    return cases, corrections


def check_density():
    ctx.prec = 100
    # Ha's major-arc tail at ten and the smallest permitted m in Shoup's sieve.
    if not arb(10).log() / arb(2).log() < arb(10) / 3:
        raise ArithmeticError("invalid logarithm intercept")
    if not 1 / (10 * arb(2).log()) < arb(3) / 20:
        raise ArithmeticError("invalid logarithm slope")
    if not arb(2) ** (-arb(3) / 5) < arb(2) / 3:
        raise ArithmeticError("invalid geometric tail ratio")
    if ((Fraction(13, 3)*3 + Fraction(3, 20)*6)/16 != Fraction(139, 160)
            or not 2*(-arb(8)).exp() < arb("0.000671")
            or not Fraction(3, 1000) + Fraction(3, 13) < Fraction(1, 4)):
        raise ArithmeticError("failed the positive-density or sieve margin")
    for c, target, balanced in (("0.79", "0.1010", False), ("0.93", "0.5057", True)):
        a = 1 - 2*arb(c)/3
        b = 1 - a
        if balanced:
            bound = 1 + b.log() - (a/(1 - 2*a)).log()**3/6
        else:
            window = (b/a).log()
            bound = window - window**2/2
        if not bound > arb(target):
            raise ArithmeticError(f"failed the density at exponent {c}")

    # log(3/2) = 2 atanh(1/5). Bound the remaining positive geometric tail.
    degree = 8
    ratio = Fraction(1, 5)
    log_lower = 2 * sum(ratio**(2*j + 1)/(2*j + 1) for j in range(degree))
    remainder_bound = 2 * ratio**(2*degree + 1)/((2*degree + 1)*(1 - ratio**2))
    if 1 - log_lower - remainder_bound <= Fraction(5945, 10000):
        raise ArithmeticError("density lower bound failed")


if __name__ == "__main__":
    phases, comparisons = check_phases()
    cases, corrections = check_signs()
    check_density()
    print(f"{phases} additive phases, {comparisons} monic polynomial comparisons.")
    print(f"{cases} extension-field factorization signs, including {corrections} "
          "nonzero low-coefficient corrections.")
    print("Certified 1 + log(2/3) > 0.5945.")
