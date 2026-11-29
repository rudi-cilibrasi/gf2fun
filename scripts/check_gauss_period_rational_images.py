"""Classify type-II Gauss-period rational images of height at most three in all degrees.

Polynomials over F2 in Y use packed integers. Multivariate coefficient
polynomials in the roots of A+YB use sets of tuples of exponents.
"""
from functools import cache
from itertools import combinations, product
from math import gcd, prod

from check_1229_period_units import trace_units
from check_gauss_period_weights import full_period_orbit, order
from make_witnesses import gcd as poly_gcd, mask_product as multiply
from period_coordinate import frobenius_indices, period_polynomial


def multivariate_product(left, right):
    terms = set()
    for a in left:
        for b in right:
            terms.symmetric_difference_update([tuple(i+j for i, j in zip(a, b))])
    return terms


@cache
def elementary(height, index):
    return {tuple(int(i in subset) for i in range(height))
            for subset in combinations(range(height), index)}


def symmetric_expansion(terms, height):
    """Eliminate the leading partition using elementary symmetric polynomials."""
    remaining = terms.copy()
    expansion = []
    while remaining:
        leading = max(remaining)
        assert leading == tuple(sorted(leading, reverse=True))
        exponents = tuple(a-b for a, b in zip(leading, leading[1:]+(0,)))
        term = {(0,)*height}
        for j, power in enumerate(exponents, start=1):
            for _ in range(power):
                term = multivariate_product(term, elementary(height, j))
        remaining ^= term
        expansion.append(exponents)
    return expansion


@cache
def universal_coefficients(height):
    unit = {(0,)*height}
    coordinates = [tuple(int(i == j) for i in range(height)) for j in range(height)]
    denominator = [unit, {coordinates[0]}, unit]
    for coordinate in coordinates[1:]:
        dickson = [set(), {coordinate}]
        while len(dickson) < len(denominator):
            dickson.append(multivariate_product(dickson[1], dickson[-1]) ^ dickson[-2])
        updated = [set() for _ in range(2*len(denominator)-1)]
        for i, term in enumerate(denominator):
            updated[2*i] ^= multivariate_product(term, term)
            for j in range(i):
                pair = multivariate_product(term, denominator[j])
                updated[i+j] ^= multivariate_product(pair, dickson[i-j])
        denominator = updated
    initial = [1, 3]
    while len(initial) < len(denominator)-1:
        initial.append((initial[-1] << 1) ^ initial[-2])
    products = []
    for mask in initial[:len(denominator)-1]:
        powers = [j for j in range(mask.bit_length()) if (mask >> j) & 1]
        products.append(set(product(powers, repeat=height)))
    return ([symmetric_expansion(terms, height) for terms in denominator],
            [symmetric_expansion(terms, height) for terms in products])


def specialize(expansion, degree, coefficients):
    leading = coefficients[-1]
    value = 0
    for exponents in expansion:
        excess = degree-sum(exponents)
        assert excess >= 0
        term = 1
        for _ in range(excess):
            term = multiply(term, leading)
        for i, power in enumerate(exponents):
            for _ in range(power):
                term = multiply(term, coefficients[-2-i])
        value ^= term
    return value


def generating_function(a, b):
    height = (a | b).bit_length()-1
    coefficients = [((a >> i) & 1) + 2*((b >> i) & 1) for i in range(height+1)]
    universal_q, universal_w = universal_coefficients(height)
    q = tuple(specialize(term, j, coefficients) for j, term in enumerate(universal_q))
    w = [specialize(term, j, coefficients) for j, term in enumerate(universal_w)]
    p = []
    for i in range(len(w)):
        value = 0
        for j in range(i+1):
            value ^= multiply(q[j], w[i-j])
        p.append(value)
    return tuple(p), q


def trim(coefficients):
    end = len(coefficients)
    while end and not coefficients[end-1]:
        end -= 1
    return tuple(coefficients[:end])


@cache
def section(mask, parity):
    return sum(((mask >> i) & 1) << (i//2) for i in range(parity, mask.bit_length(), 2))


@cache
def sparse_indices(p, q):
    numerators = [trim(p)]
    ids = {numerators[0]: 0}
    transitions = []
    for state in numerators:
        expanded = [0]*(len(state)+len(q)-1)
        for i, left in enumerate(state):
            for j, right in enumerate(q):
                expanded[i+j] ^= multiply(left, right)
        row = []
        for digit, parity in product(range(2), repeat=2):
            child = trim([section(v, parity) for v in expanded[digit::2]])
            if child not in ids:
                ids[child] = len(numerators)
                numerators.append(child)
            row.append(ids[child])
        transitions.append(row)

    weights = [tuple(v[0].bit_count() if v else 0 for v in numerators)]
    ids = {weights[0]: 0}
    edges = []
    for state in weights:
        row = []
        for digit in range(2):
            child = tuple(min(6, state[t[2*digit]]+state[t[2*digit+1]]) for t in transitions)
            if child not in ids:
                ids[child] = len(weights)
                weights.append(child)
            row.append(ids[child])
        edges.append(row)

    productive = {i for i, v in enumerate(weights) if v[0] <= 5}
    while True:
        more = {i for i, row in enumerate(edges) if productive.intersection(row)} - productive
        if not more:
            break
        productive.update(more)
    accepted = {}

    def visit(i, n, path):
        if i not in productive:
            return
        if i in path:
            raise ArithmeticError("infinitely many sparse indices in this rational image")
        if weights[i][0] <= 5:
            accepted[n] = weights[i][0]
        for digit, child in enumerate(edges[i]):
            visit(child, 2*n+digit, path | {i})

    visit(edges[0][1], 1, set())
    return accepted


def resultant(p, q, n):
    coefficients = []
    for i in range(n+1):
        value = p[i] if i < len(p) else 0
        for j in range(1, min(i+1, len(q))):
            value ^= multiply(q[j], coefficients[i-j])
        coefficients.append(value)
    return coefficients[-1]


def unit_logs(n):
    group = (1 << n)-1
    factors = [(3, 1, (3,)), (5, 2, (5,)), (7, 3, (7,)), (9, 3, (3,))]
    indices = frobenius_indices(n)
    irreducibles = {2: 1}
    units = trace_units(factors)
    for t, _, primes in factors:
        twice = (1 << indices[t//prod(primes)]) * prod((1 << indices[p])-1 for p in primes)
        irreducibles[units[t]] = twice * pow(2, -1, group) % group
    logs = {1: 0}
    for mask in range(2, 16):
        logs[mask] = next((logs[v]+e) % group for u, e in irreducibles.items()
                          for v in logs if multiply(u, v) == mask)
    return logs


def main():
    from check_factor_base import irreducible, polynomial

    n = 1229
    logs = unit_logs(n)
    raw, full_degree, primitive, large = set(), set(), {}, []
    for a in range(2, 16):
        for b in range(1, a):
            if poly_gcd(a, b) != 1:
                continue
            p, q = generating_function(a, b)
            accepted = sparse_indices(p, q)
            raw.update(accepted)
            for d, count in accepted.items():
                if d < 2 or not full_period_orbit(d):
                    continue
                field = period_polynomial(d)
                numerator, denominator = polynomial(a) % field, polynomial(b) % field
                if not numerator or not denominator:
                    continue
                value = numerator * denominator.xgcd(field)[1] % field
                image = resultant(p, q, d)
                if image.bit_length() != d+1 or not irreducible(polynomial(image)):
                    continue
                assert image.bit_count() == count and polynomial(image).compose_mod(value, field) == 0
                full_degree.add(d)
                if order(image, d) == (1 << d)-1:
                    primitive.setdefault(d, set()).add(image)
            image = resultant(p, q, n)
            assert image.bit_length() == n+1 and gcd(logs[a]-logs[b], (1 << n)-1) == 1
            large.append((image.bit_count(), a, b))
    assert len(large) == 63
    assert raw == set(range(1, 18)) | {21,22,23,24,27,28,30,31,32,127,128,511,512}
    assert sorted(primitive) == [2,3,5,6,9,11,14,23,30]
    assert primitive[23] == {0x900141} and primitive[30] == {0x61020001}
    assert raw == set(range(1, 18)) | {21,22,23,24,27,28,30,31,32,127,128,511,512}
    assert full_degree == set(primitive) and len(large) == 63
    assert sorted(large)[:3] == [(85,8,1),(105,4,3),(109,7,3)]
    print("All 126 rational maps checked. Primitive sparse degrees:", *sorted(primitive))
    print("1229 minimum weight is 85, attained by cubing and reciprocal cubing.")


if __name__ == '__main__':
    main()
