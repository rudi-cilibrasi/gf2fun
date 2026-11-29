"""Certify primitive binary polynomials with at most 299 terms in degree 1229."""

from fractions import Fraction
from math import comb, isqrt, prod

from check_1229_weight_density import PRIMES
from check_1229_signed_weight import autocorrelation, capped_lower, tail_bound
from check_primitive_weight_bound import krawtchouk_row


N = 1229
D = 520
SIGNED_BITS = 20
LEVEL = 226
START = 90
CUTOFF = 301
FREQUENCY = (
    9545244862007685120, 2365989149856391168, 569198569369315648,
    132497566135585136, 29730038356004148, 6399252140969411, 1312957437171020,
    254547426540128, 46041878663543, 7614369527480, 1110386466025,
    131936735765, 10000000000,
)
# Each pair gives a Walsh coefficient a/2**b at the corresponding weight.
SUBGROUP_FREQUENCY = (
    (54473104833, 32), (40841435430, 34), (38063954458, 36), (65144632933, 39),
    (59087830144, 41), (50034522736, 43), (43233950050, 45), (35082214419, 47),
    (56817362567, 50), (43297873450, 52), (64598692353, 55), (45316433241, 57),
    (61017688854, 60), (38398607606, 62), (45405718175, 65), (49221438212, 68),
    (49103233662, 71), (42323561895, 74), (66696299942, 78), (36552516519, 81),
    (40050052117, 85),
)


def check():
    group = 2**N-1
    # The cofactor trial-division certificate gives this strict prime floor.
    least = 8317007399072301058
    cofactor, remainder = divmod(group, prod(PRIMES))
    reciprocal_sum = sum(Fraction(1, p) for p in PRIMES) + Fraction(14, least)
    if remainder or cofactor >= least**15 or reciprocal_sum >= Fraction(1, 20000):
        raise ArithmeticError("order-prime budget failed")
    root_error = Fraction(2**D * (isqrt(group)+1), group)
    cap = CUTOFF-2-START
    constant = cap-Fraction(D+SIGNED_BITS, 2)
    mass = autocorrelation(D, FREQUENCY, 0)
    peak = sum(comb(D, i)*g for i, g in enumerate(FREQUENCY))**2
    overlap = [Fraction(autocorrelation(D, FREQUENCY, w), mass)
               for w in range(2*len(FREQUENCY)-1)] + [Fraction(0)]
    main = constant+D*overlap[1]/2

    signed_norm = 0
    for w, value in enumerate(overlap):
        adjacent = w*overlap[w-1] if w else 0
        if w+1 < len(overlap):
            adjacent += (D-w)*overlap[w+1]
        signed_norm += comb(D, w)*abs(constant*value+Fraction(adjacent, 2))
    # sqrt(2) < 99/70. The two signs at each depth each have coefficient 1/2.
    sign_cost = sum((2*D+i)*2**((i-1)//2)*(Fraction(99, 70) if i%2 == 0 else 1)
                    for i in range(1, SIGNED_BITS//2+1))
    field_cost = root_error*(2*D*signed_norm+Fraction(peak, mass)*sign_cost)

    coeffs = [Fraction(a, 2**b) for a, b in SUBGROUP_FREQUENCY]
    subgroup_norm = sum(comb(D, k)*abs(v) for k, v in enumerate(coeffs))
    deficit = 0
    for i in range(D+1):
        row = krawtchouk_row(D, i, len(coeffs)-1)
        w = Fraction(sum(g*r for g, r in zip(FREQUENCY, row))**2, mass)
        v = sum(a*r for a, r in zip(coeffs, row, strict=True))
        deficit += comb(D, i)*(max(0, w-v)+17*max(0, -v))

    polynomial_factor = Fraction(N*2**(N-1), group)
    subgroup_cost = cap*(coeffs[0]/20000+18*2*D*root_error*subgroup_norm
                         +polynomial_factor*deficit/2**D)
    tail = polynomial_factor*tail_bound(
        D, SIGNED_BITS, N-1-2*D-SIGNED_BITS, FREQUENCY, LEVEL, START,
        joint=True, memory_step=2,
    )
    score = main-field_cost-subgroup_cost-tail
    if score <= Fraction(74, 1000):
        raise ArithmeticError("signed score failed")
    lower = capped_lower(FREQUENCY, CUTOFF, peak//2**29,
                         score*mass*group/(N*2**D), d=D)
    if lower <= 2**647 or 2*lower-2**(N-1-2*D) <= 2**648:
        raise ArithmeticError("ordinary count failed")
    print(f"Normalized signed score exceeds {int(10**6*score)}/1000000.")
    print("More than 2^647 primitive polynomials realize each prescribed end.")
    print("More than 2^648 primitive degree-1229 polynomials have at most 299 terms.")


if __name__ == "__main__":
    check()
