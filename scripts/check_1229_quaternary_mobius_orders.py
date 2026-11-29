"""Count exact multiplicative orders for fractional-linear and split-polynomial norms.

Requires python-flint 0.9.0 and numpy. The projected and complementary
logarithms use the two published quaternary norm archives. The calculation
also checks the normalization by full-field powering on every orbit degree.
"""
import json
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, gcd, prod

from check_1229_factor_base_pairs import cofactor_products
from check_1229_quartic_norm_logs import field_values, supplements
from check_1229_quaternary_fibre_logs import Constants as Field
from check_1229_quaternary_mobius_norms import endpoints
from check_1229_quaternary_pencils import Constants
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def distributions(values, weights, primes):
    # Each pair of distinct point-orbits contributes w_i*w_j ordered points.
    # Products also admit repeated points. The infinity/infinity product is 1.
    masks = range(1 << len(primes))
    differences, sums = {}, {}
    diagonal = sum(w*w for w in weights)
    for mask in masks:
        divisor = prod(p for j, p in enumerate(primes) if mask >> j & 1)
        counts = Counter()
        for e, w in zip(values, weights, strict=True):
            counts[e % divisor] += w
        differences[mask] = sum(c*c for c in counts.values()) - diagonal
        ordered = sum(c*counts[-r % divisor] for r, c in counts.items())
        sums[mask] = (ordered + counts[0])//2 - 1
    result = []
    for counts in (differences, sums):
        for j in range(len(primes)):
            for mask in masks:
                if not (mask >> j & 1):
                    counts[mask] -= counts[mask | (1 << j)]
        if any(c < 0 for c in counts.values()):
            raise ArithmeticError("negative index multiplicity")
        result.append({prod(p for j, p in enumerate(primes) if mask >> j & 1): c
                       for mask, c in counts.items() if c})
    return result


def verify_norm_injectivity():
    model = next(row for row in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if row["id"] == 21149)
    field = polynomial(int(model["binary_modulus_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    x = polynomial(2)
    y = x.pow_mod(1 << 1229, field)
    if (omega*omega+omega+1) % field != 0:
        raise ArithmeticError("incorrect quaternary basis")
    powers = [polynomial(1)]
    for _ in range(34):
        powers.append(powers[-1]*x % field)
    pivots = {}
    yj = polynomial(1)
    for _ in range(35):
        for xi in powers:
            z = xi*yj % field
            for coefficient in (z, z*omega % field):
                bits = mask_of(coefficient)
                while bits and bits.bit_length() in pivots:
                    bits ^= pivots[bits.bit_length()]
                if not bits:
                    raise ArithmeticError("dependent quaternary bivariate monomials")
                pivots[bits.bit_length()] = bits
        yj = yj*y % field
    if len(pivots) != 2450:
        raise ArithmeticError("wrong binary rank for the norm injection")


def check_counting():
    primes, values, weights = (3, 5), (0, 2, 3, 8, 10, 13, 15), (1, 3, 1, 2, 3, 1, 2)
    labels = [i for i, w in enumerate(weights) for _ in range(w)]
    ratios = Counter(gcd(values[i]-values[j], 15) for i in labels for j in labels if i != j)
    products = Counter(gcd(values[i]+values[j], 15)
                       for i, j in combinations_with_replacement(labels, 2) if (i, j) != (0, 0))
    if distributions(values, weights, primes) != [ratios, products]:
        raise ArithmeticError("weighted classification disagrees with direct small example")


def verify_normalization(m, rows, weights, small):
    constant = Field(m)
    samples = {d: next((int(t), e) for (t, e), w in zip(rows, weights) if w == d)
               for d in sorted(set(weights))}
    places, wanted = [], []
    for d, (t, e) in samples.items():
        coefficients = [1]
        v = t
        for _ in range(d):
            coefficients = constant.product(coefficients, [v, 1])
            v = constant.power(v, 4)
        if v != t:
            raise ArithmeticError("incorrect orbit representative")
        places.append(constant.pack(coefficients))
        # The input e already includes the factor m. Norm(P(x)) has exponent d*e/m.
        projected = d*e*pow(m, -1, COFACTOR) % COFACTOR
        complement = d*small[t] % KNOWN
        wanted.append(projected + COFACTOR*((complement-projected)*pow(COFACTOR, -1, KNOWN) % KNOWN))
    modulus, images = field_values(places, m)
    x, field = polynomial(2), polynomial(modulus)
    if any(x.pow_mod(exponent, field) != polynomial(v)
           for exponent, v in zip(wanted, images, strict=True)):
        raise ArithmeticError("source-field power fails the common logarithm normalization")


def census(m):
    points = endpoints(m)
    finite = points[1:]
    f = Constants(1 << m)
    sizes = Counter(map(int, f.key))
    weights = [sizes[int(t)] for t, _ in finite]
    expected = {1: 4, 3: 20, 9: 29120} if m == 9 else {1: 4, 2: 6, 5: 204, 10: 104754}
    if Counter(weights) != expected:
        raise ArithmeticError("incorrect ordinary place degree counts")
    q = 4**m
    small = supplements(m)
    if sum(weights) != q or set(small) != set(sizes) or gcd(m, GROUP) != 1:
        raise ArithmeticError("incomplete set of endpoints")
    verify_normalization(m, finite, weights, small)
    exponents = [e for _, e in finite]
    if any(gcd(e, COFACTOR) != 1 for e in exponents):
        raise ArithmeticError("nonunit finite endpoint at the unresolved cofactor")
    receipts = cofactor_products(exponents)
    w = [1, *weights]
    values = [0, *(m*small[int(t)] for t, _ in finite)]
    distributions_by_source = distributions(values, w, PRIMES)
    ratio, product = [{str(index): (q-1)*count for index, count in sorted(h.items())}
                      for h in distributions_by_source]
    ratio["identity"] = (q-1)*sum(k*(k-1) for k in w)
    product["identity"] = q-1
    if sum(ratio.values()) != q*(q*q-1) or sum(product.values()) != (q-1)*(q+1)*(q+2)//2:
        raise ArithmeticError("weighted census has an incorrect total")
    unweighted = distributions(values, [1]*len(values), PRIMES)
    union = Counter(unweighted[0]) + Counter(unweighted[1])
    union.subtract(gcd(e, KNOWN) for e in values[1:])
    distinct = {str(k): v for k, v in sorted(union.items()) if v}
    distinct["identity"] = 1
    count = len(finite)
    if sum(distinct.values()) != 1 + 3*count*(count+1)//2:
        raise ArithmeticError("wrong count of distinct norm values")
    full_degree = [v for v, d in zip(values[1:], weights, strict=True) if d == m]
    maxima = [max(Counter(v % prime for v in full_degree).values()) for prime in PRIMES]
    return {"cofactor_products": receipts, "PGL2": ratio, "split_polynomials": product,
            "known_class_maxima": maxima,
            "distinct_union": distinct}


def rational_count(degrees, a, b):
    coefficients = [1]+[0]*max(a, b)
    for d, number in degrees.items():
        old = coefficients
        coefficients = [sum(comb(number+j-1, j)*old[i-j*d] for j in range(i//d+1))
                        for i in range(len(old))]

    @cache
    def reduced(u, v):
        all_pairs = sum(coefficients[:u+1])*sum(coefficients[:v+1])
        return all_pairs - sum(coefficients[k]*reduced(u-k, v-k)
                               for k in range(1, min(u, v)+1))
    return reduced(a, b)


def bounded_rationals(results):
    places = {1: 4, 2: 6, 3: 20, 5: 204, 9: 29120, 10: 104754}
    eligible = rational_count(places, 17, 17)
    rows = []
    lower = 0
    for d in (10, 9):
        for unrestricted in (True, False):
            degrees = {k: n for k, n in places.items() if k < d or (unrestricted and k == d)}
            fixed = rational_count(degrees, 17-d, 17)
            good = places[d] - 13 - sum(results[str(d)]["known_class_maxima"]) - int(unrestricted)
            rows.append([d, unrestricted, fixed, good])
            lower += fixed*good
    return {"eligible": eligible, "primitive_lower_bound": lower, "groups": rows}


def main():
    check_counting()
    verify_norm_injectivity()
    receipt = json.loads((DATA/"degree-1229-quaternary-mobius-orders.json").read_text())
    for m in (9, 10):
        result = census(m)
        if result != receipt[str(m)]:
            raise ArithmeticError(f"incorrect index distribution or cofactor products for m={m}")
        print(f"m={m}: {result['PGL2']} (PGL2), {result['split_polynomials']} (split polynomials).",
              flush=True)
    bounds = bounded_rationals(receipt)
    if bounds != receipt["bounded_rationals"]:
        raise ArithmeticError("incorrect lower bound for the distinct primitive rational norms")
    print(f"{bounds['primitive_lower_bound']:,} certified as a lower bound among "
          f"{bounds['eligible']:,} distinct rational norms.")


if __name__ == "__main__":
    main()
