"""Check the dyadic support estimate, binary sign, and a six-image primitive fibre."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_product_range import prime_index_powers


@cache
def extensions(state, digits):
    """Read one high bit and one low-output bit, retaining cheapest carries."""
    successors = []
    for high, bit in product(range(2), repeat=2):
        costs = [None] * 3
        for carry, cost in enumerate(state):
            if cost is None:
                continue
            for digit in ((0,) if high else digits):
                total = carry + digit
                if total % 2 != bit:
                    continue
                new = cost + int(bool(high or digit))
                out = total // 2
                if costs[out] is None or new < costs[out]:
                    costs[out] = new
        reachable = [v for v in costs if v is not None]
        if reachable:
            shift = min(reachable)
            successors.append((tuple(None if v is None else v - shift for v in costs), shift))
    return successors


def cost_counts(length, digits):
    counts = Counter({((0, None, None), 0): 1})
    for _ in range(length):
        new = Counter()
        for (state, cost), count in counts.items():
            for out, shift in extensions(state, digits):
                new[out, cost + shift] += count
        counts = new
    result = Counter()
    for (state, cost), count in counts.items():
        for delta in state:
            if delta is not None:
                result[cost + delta] += count
    return result


def direct_counts(length, digits):
    cheapest = {}
    for choices in product(range(4), repeat=length):
        high = sum((c == 3) << i for i, c in enumerate(choices))
        low = sum((digits[c] if c < 3 else 0) << i for i, c in enumerate(choices))
        cost = sum(c != 0 for c in choices)
        key = high, low
        cheapest[key] = min(cheapest.get(key, cost), cost)
    return Counter(cheapest.values())


def check_support():
    length = 128
    # y=3/7 and E = log2(P_B(y))/(2B) - log2(y)/4 < 209/250.
    for digits in ((0, 2, 3), (0, 1, 3)):
        for small in range(1, 7):
            assert cost_counts(small, digits) == direct_counts(small, digits)
        counts = cost_counts(length, digits)
        numerator = sum(c * 3**i * 7**(length - i) for i, c in counts.items())
        # P_B(y)^2 * (7/3)^B < 2^(4 B * 209/250).
        assert numerator**500 < (21**(250*length) << (4*length*209))
        print(f"digits {digits}, 7^{length} P_{length}(3/7) = {numerator}")


def check_signs():
    count = 0
    for k in range(1, 7):
        field = fq_default_ctx(2, k)
        ring = fq_default_poly_ctx(field)
        x = ring.gen()
        for mask in range(1, 1 << k):
            t = field([(mask >> j) & 1 for j in range(k)])
            for d in (8, 16, 32):
                f = x**d + x**3 + x**2 + ring([t])
                factors = f.factor()[1]
                assert all(m == 1 for _, m in factors)
                assert (d - len(factors)) % 2 == int(t.inverse().trace())
                count += 1
    print(f"{count} distinct extension-field factorization signs checked")


def check_fibre():
    x = nmod_poly([0, 1], 2)
    h = x**8 + x**3 + x**2
    outer = x**32 + x**16 + x**11 + x + 1
    f = outer(h)
    n = f.degree()
    assert n == 256 and f.factor()[1] == [(f, 1)]
    three_charts = (f, f(x+1), f.reverse()(x+1))
    assert [sum(int(c) for c in p) for p in three_charts] == [31, 43, 123]

    primes = [3, 5, 17, 257, 641, 65537, 274177, 6700417,
              67280421310721, 59649589127497217, 5704689200685129054721]
    order = (1 << n) - 1
    assert prod(primes) == order and all(fmpz(p).is_prime() for p in primes)
    ratio = x*(x+1).pow_mod(order-1, f) % f
    values = [x, x+1, ratio]
    for v in values:
        assert v.pow_mod(order, f) == 1
        assert all(w != 1 for _, w in prime_index_powers(v, order, primes, f))
    values += [v.pow_mod(order - 1, f) for v in values]
    seen = set()
    for v in values:
        w = v
        for _ in range(n):
            key = tuple(int(c) for c in w)
            assert key not in seen
            seen.add(key)
            w = w.pow_mod(2, f)
        assert w == v
    print(f"degree {n}, weights 31, 43, 123 and their reciprocals, {len(seen)} distinct full-order conjugates")


if __name__ == "__main__":
    check_support()
    check_signs()
    check_fibre()
