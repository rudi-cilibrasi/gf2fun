"""Check the signed Ore products in small lifted fields and the large bounds."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, prod

from flint import nmod_poly

from check_ore_components import common_scale
from check_ore_lifts import lifted_support
from check_ore_norms import from_support, support
from make_witnesses import mask_product, primitive, remainder, x_power


def verify_small(seed, prime_factors, terms):
    s = seed.bit_length() - 1
    n = (1 << s) - 1
    assert primitive(s, seed, prime_factors)
    assert len({j % n for j, sign in terms}) == len(terms)
    t = len(terms)
    ceiling = (s + t - 1) // t
    b = s - ceiling
    c = ceiling - (t - 1).bit_length()
    assert c >= 2
    size = 1 << (c // 2)
    points = [x_power(j % n, seed) for j, sign in terms]
    scalar = common_scale(points, seed, s, s - b - 1)
    indices = [remainder(mask_product(scalar, point), seed) for point in points]
    assert len(set(indices)) == t and max(indices).bit_length() <= b + 1

    lift = from_support(lifted_support(support(seed)))
    x = nmod_poly([0, 1], 2)
    group_size = (1 << n) - 1
    exponent = sum(sign << j for j, sign in terms)
    conjugate_logs = {x_power(j, seed): j for j in range(n)}
    conjugates = {g: x.pow_mod(1 << conjugate_logs[g], lift) for g in indices}
    # U is a multiset of L_a. Independently evaluate each factor using its
    # seed-field logarithm and compare the entire signed product in the lift.
    labels = range(1, 2 * size, 2)
    values = set()
    for word in combinations_with_replacement([0, *labels], size - 1):
        arguments = [a for a in word if a]
        log_at_scalar = sum(1 << conjugate_logs[remainder(mask_product(a, scalar), seed)]
                            for a in arguments)
        actual = nmod_poly([1], 2)
        for g, (j, sign) in zip(indices, terms, strict=True):
            value = prod((linearized(a, conjugates[g], lift) for a in arguments),
                         start=nmod_poly([1], 2)) % lift
            if sign < 0:
                gcd, inverse, _ = value.xgcd(lift)
                assert gcd == 1
                value = inverse % lift
            actual = actual * value % lift
        assert actual == x.pow_mod(log_at_scalar * exponent % group_size, lift)
        values.add(tuple(actual.coeffs()))
    expected = comb(2 * size - 1, size)
    assert len(values) == expected
    return expected


def linearized(mask, value, modulus):
    result = nmod_poly([], 2)
    for bit in range(mask.bit_length()):
        if mask >> bit & 1:
            result += value
        value = value * value % modulus
    return result


def verify_rows(seed, factors, terms):
    """Build the good rows and enumerate subset products in the lifted field."""
    s = seed.bit_length() - 1
    n = (1 << s) - 1
    assert primitive(s, seed, factors)
    t = len(terms)
    b = t * s // (t + 1)
    points = [x_power(j % n, seed) for j, sign in terms]
    vectors = {v: [remainder(mask_product(v, a), seed) for a in points]
               for v in range(1, 1 << s)}
    vectors = {v: row for v, row in vectors.items() if max(row).bit_length() <= b + 1}
    dimension = (len(vectors) + 1).bit_length() - 1
    assert (1 << dimension) == len(vectors) + 1
    assert dimension >= t * (b + 1) - (t - 1) * s and dimension >= 1
    rows = {}
    for v, polys in vectors.items():
        row = {}
        for (_, sign), h in zip(terms, polys, strict=True):
            e = (h & -h).bit_length() - 1
            core = h >> e
            row[core] = row.get(core, 0) + sign * (1 << e)
        assert all(row.values())
        rows[v] = row
    assert len({a for row in rows.values() for a in row}) >= 1 << (dimension - 1)

    # Row operations retain the independent original rows as field witnesses.
    basis = {}
    witnesses = []
    for v, row in rows.items():
        vector = {a: Fraction(z) for a, z in row.items()}
        while vector:
            a = min(vector)
            if a not in basis:
                basis[a] = {i: z / vector[a] for i, z in vector.items()}
                witnesses.append(v)
                break
            scale = vector[a]
            for i, z in basis[a].items():
                vector[i] = vector.get(i, 0) - scale * z
                if not vector[i]:
                    del vector[i]
    assert len(basis) * t >= 1 << (dimension - 1)
    width = max(sum(e == 1 for j, e in terms), sum(e == -1 for j, e in terms))
    height = min(len(basis), (n - 1) // (width * (1 << b)), 7)
    lift = from_support(lifted_support(support(seed)))
    x = nmod_poly([0, 1], 2)
    logs = {x_power(j, seed): j for j in range(n)}
    generators = []
    for v in witnesses[:max(height, 8)]:
        direct = nmod_poly([1], 2)
        for h, (j, sign) in zip(vectors[v], terms, strict=True):
            value = x.pow_mod(1 << logs[h], lift)
            if sign < 0:
                gcd, inv, _ = value.xgcd(lift)
                assert gcd == 1
                value = inv
            direct = direct * value % lift
        exponent = sum((sign << j) for j, sign in terms) * (1 << logs[v])
        assert direct == x.pow_mod(exponent % ((1 << n) - 1), lift)
        generators.append(direct)
    values = [nmod_poly([1], 2)]
    for generator in generators[:height]:
        values += [y * generator % lift for y in values]
    assert len({tuple(y.coeffs()) for y in values}) == 1 << height
    balanced = min((n - 1) // (2 * width * (1 << b)), 2, len(generators) // 4)
    balanced -= balanced % 2
    signed_values = set()
    if balanced:
        pool = generators[:4 * balanced]
        inverse = [g.xgcd(lift)[1] % lift for g in pool]
        for positive in combinations(range(len(pool)), balanced // 2):
            remaining = [i for i in range(len(pool)) if i not in positive]
            numerator = prod((pool[i] for i in positive), start=nmod_poly([1], 2))
            for negative in combinations(remaining, balanced // 2):
                denominator = prod((inverse[i] for i in negative), start=nmod_poly([1], 2))
                signed_values.add(tuple((numerator * denominator % lift).coeffs()))
        assert len(signed_values) == comb(4 * balanced, balanced) * comb(balanced, balanced // 2)
    return len(rows), len(basis), height, len(signed_values)


def main():
    for seed, primes, terms in [
        (0x11d, (3, 5, 17), [(0, -1), (85, 1)]),
        (0x805, (23, 89), [(0, -1), (89, 1)]),
        (0x805, (23, 89), [(0, 1), (7, -1), (29, -1)]),
    ]:
        count = verify_small(seed, primes, terms)
        print(f'seed {seed:#x}, signed terms {terms}: {count} distinct verified powers')
    for seed, primes, terms in [
        (0x11d, (3, 5, 17), [(0, -1), (85, 1)]),
        (0x805, (23, 89), [(0, -1), (89, 1)]),
    ]:
        rows, rank, height, signed = verify_rows(seed, primes, terms)
        assert signed == 56
        print(f'seed {seed:#x}: {rows} rows, rank {rank}, {1 << height} subsets and {signed} balanced words')
    for s, p, expected in [(136883, 536581361, 45628), (173867, 52536637502689, 57956),
                           (221509, 292391881, 73837)]:
        n = (1 << s) - 1
        assert n % p == 0 and n % s != 0 and (n // p) % p
        q, e = divmod(s, 3)
        b = s - q
        dimension = 2 * (b + 1) - s
        j = (1 << (q - 1)) - 8
        assert e in (1, 2) and j % 8 == 0
        assert (1 << (dimension - 1)) // 2 >= 4 * j and (2 * j << b) < n
        assert 256**5 > (1 << 16) * 27**5
        assert 21 * j - 25 * q > 5 * ((1 << (q + 1)) + p) and expected == q + 1
        print(f's = {s}: full-degree part exceeds 2^(2^{expected})')


if __name__ == '__main__':
    main()
