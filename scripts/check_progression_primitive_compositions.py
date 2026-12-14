"""Verify the run exponent, discriminant signs and primitive sextuples in degree 256."""
from fractions import Fraction
from math import prod

from flint import fmpz, fmpz_mpoly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_product_range import prime_index_powers


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def run_weight(length):
    return ((1 << (length + 2)) - (-1)**length) // 3


def power_weight(i):
    return prod(run_weight(len(run)) for run in bin(i)[2:].split("0"))


def support():
    bound = 48

    # Bracket natural logarithms with the atanh series on [1,2].
    def log_bracket(num, den):
        t = Fraction(num-den, num+den)
        require(0 <= t <= Fraction(1, 3), "bad log reduction")
        approx = 2*sum(t**i/i for i in range(1, 29, 2))
        return approx, approx + 2*t**29/(29*(1-t*t))

    lo2, hi2 = log_bracket(2, 1)
    left = right = Fraction(0)
    for j in range(1, bound+1):
        lo, hi = log_bracket(run_weight(j), 1 << j)
        left += (j+lo/hi2)/(1 << (j+2))
        right += (j+hi/lo2)/(1 << (j+2))
    right += Fraction(bound+4, 1 << (bound+2))
    require(Fraction(62028302992, 10**11) < left <= right < Fraction(62028302993, 10**11),
            "sharp log bracket failed")

    p = 1
    for i in range(4096):
        require(p.bit_count() == power_weight(i), "wrong power weight")
        p ^= (p << 1) ^ (p << 2)

    # Enumerate every exponent pair attainable before cancellations in
    # powers of 1+U^2+UV+V^2+U+V. Keep the fewest active binary slots.
    costs = {(0, 0): 0}
    for i in range(8):
        new = costs.copy()
        for (a, b), value in costs.items():
            for c, d in ((2, 0), (1, 1), (0, 2), (1, 0), (0, 1)):
                key = a+(c << i), b+(d << i)
                new[key] = min(new.get(key, value+1), value+1)
        costs = new
        require(all((a | b).bit_count() <= value for (a, b), value in costs.items()),
                "too many occupied positions")
    print("Run exponent between 0.62028302992 and 0.62028302993. Both charts checked.")


def signs():
    ring = fmpz_mpoly_ctx.get(("x", "t"))
    x, t = ring.gens()
    for b in range(2, 33, 2):
        f = x**(2*b) + x**(b+1) + x**2 + t
        disc = f.resultant(f.derivative(0), 0)
        expected = (1+2*b)*t**b + 4*t
        require(all(int(c) % 8 == 0 for c in (disc-expected).to_dict().values()),
                f"wrong integral discriminant at b={b}")
    count = 0
    for k in range(1, 6):
        field = fq_default_ctx(2, k)
        ring = fq_default_poly_ctx(field)
        x = ring.gen()
        for m in range(1, 1 << k):
            t = field([(m >> i) & 1 for i in range(k)])
            for b in range(2, 17, 2):
                f = x**(2*b) + x**(b+1) + x**2 + ring([t])
                factors = f.factor()[1]
                sign = (t.inverse()**(b-1) + field(b//2 % 2)).trace()
                require(all(e == 1 for _, e in factors) and len(factors) % 2 == int(sign),
                        "Frobenius sign disagrees with factorization")
                count += 1
    print(f"16 integral discriminants and {count} extension-field signs checked.")


def fibres():
    primes = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721,
              59649589127497217, 5704689200685129054721]
    order = (1 << 256)-1
    require(prod(primes) == order and all(fmpz(p).is_prime() for p in primes), "bad order factors")
    x = nmod_poly([0, 1], 2)
    for b, taps, weights in [(16, (2, 3, 6), [17, 41, 99]), (4, (1, 2, 3, 5, 16), [23, 29, 121])]:
        outer = sum((x**j for j in taps), x**(128//b)+1)
        f = outer(x**(2*b)+x**(b+1)+x**2)
        require(f.degree() == 256, "incorrect degree")
        charts = [f, f(x+1), f.reverse()(x+1)]
        require([sum(map(int, h)) for h in charts] == weights, "wrong chart weights")
        seen = set()
        for h in charts:
            require(h.factor()[1] == [(h, 1)] and x.pow_mod(order, h) == 1, "bad chart")
            require(all(a != 1 for _, a in prime_index_powers(x, order, primes, h)),
                    "proper order")
            seen.update(tuple(map(int, p)) for p in (h, h.reverse()))
        require(len(seen) == 6, "repeated projective orbit")
        print(f"Inner degree {2*b}, weights {weights} and reciprocals. Six distinct primitive polynomials.")


if __name__ == "__main__":
    signs()
    fibres()
    support()
