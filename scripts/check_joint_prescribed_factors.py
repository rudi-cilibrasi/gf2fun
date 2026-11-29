"""Replay the finite simultaneous primitive-factor examples in the prescribed-factor section."""
from itertools import combinations_with_replacement, product
import json
from math import gcd, lcm, prod
from pathlib import Path

from flint import fmpz, nmod_poly


def prime_divisors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def poly_gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def mul(a, b, modulus):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return c


def power(a, n, modulus):
    v = 1
    while n:
        if n & 1:
            v = mul(v, a, modulus)
        a = mul(a, a, modulus)
        n >>= 1
    return v


def is_primitive(modulus):
    d = modulus.bit_length()-1
    q = 1 << d
    if power(2, q, modulus) != 2 or any(
            poly_gcd(power(2, 1 << (d//p), modulus) ^ 2, modulus) != 1
            for p in prime_divisors(d)):
        return False
    return all(power(2, (q-1)//p, modulus) != 1 for p in prime_divisors(q-1))


def is_sidon(taps):
    return len({a+b for a, b in combinations_with_replacement(taps, 2)}) == 15


def powers(modulus, n):
    v = 1
    table = []
    for _ in range(n+1):
        table.append(v)
        v = mul(v, 2, modulus)
    return table


def count_supports(n, moduli):
    # Packing the field coordinates into disjoint bit ranges makes XOR
    # the addition in the product. The tuple of primitive roots has order > n.
    v = [0]*(n+1)
    width = 0
    for modulus in moduli:
        values = powers(modulus, n)
        for i, x in enumerate(values):
            v[i] |= x << width
        width += modulus.bit_length()-1
    if len(set(v)) != n+1:
        raise ArithmeticError('the powers in the requested interval overlap')
    target = v[0] ^ v[n]
    index = {x: i for i, x in enumerate(v)}
    hits = 0
    for a in range(1, n-1, 2 if n & 1 else 1):
        for b in range(a+2 if n & 1 else a+1, n, 2 if n & 1 else 1):
            c = index.get(target ^ v[a] ^ v[b], 0)
            if not b < c < n or ((a & 1)+(b & 1)+(c & 1) != (3 if n & 1 else 1)):
                continue
            taps = (0, a, b, c, n)
            if gcd(n, a, b, c) == 1 and is_sidon(taps):
                hits += 1
    return hits


def ranges():
    expected = {35: (3, 8), 45: (7, 12), 62: (74, 79),
                93: (22, 32), 120: (169, 182), 155: (131, 141),
                256: (214, 253), 315: (121, 161), 434: (1152, 1201)}
    for degrees, ns in [((3, 4), (35, 45, 62)), ((4, 5), (93, 120, 155)),
                        ((3, 4, 5), (256, 315, 434))]:
        choices = [[f for f in range((1 << d)+1, 1 << (d+1), 2) if is_primitive(f)]
                   for d in degrees]
        for n in ns:
            counts = [count_supports(n, ms) for ms in product(*choices)]
            if (min(counts), max(counts)) != expected[n]:
                raise ArithmeticError(f'inconsistent count in degree {n}')
            print(n, degrees, *expected[n])


def degree_1229_prescriptions():
    for degrees, size, limits in [((3, 5, 7), 216, (1033, 1272)),
                                  ((7, 8), 288, (1068, 1272))]:
        choices = [[f for f in range((1 << d)+1, 1 << (d+1), 2) if is_primitive(f)]
                   for d in degrees]
        counts = {ms: count_supports(1229, ms) for ms in product(*choices)}
        if len(counts) != size or (min(counts.values()), max(counts.values())) != limits:
            raise ArithmeticError(f'inconsistent degree-1229 counts for {degrees}')
        if degrees == (7, 8):
            masks = (0x8f, 0x12d)
            taps = (0, 3, 35, 107, 1229)
            f = sum(1 << i for i in taps)
            if (counts[masks] != 1170 or not is_sidon(taps)
                    or any(rem(f, mask) for mask in masks)):
                raise ArithmeticError('incorrect simultaneous sparse-factor example')
        print(1229, degrees, size, 'prescriptions, range', *limits)


def field_polynomial(mask):
    return nmod_poly([(mask >> i) & 1 for i in range(mask.bit_length())], 2)


def large_witnesses():
    path = Path(__file__).resolve().parents[1] / 'data/degree-1229-joint-primitive-factors.json'
    archive = json.loads(path.read_text())
    primes = {}
    for degree, raw in archive['integer_factorizations'].items():
        d = int(degree)
        fs = {int(p): e for p, e in raw.items()}
        if (not all(e > 0 and fmpz(p).is_prime() for p, e in fs.items())
                or prod(p**e for p, e in fs.items()) != (1 << d)-1):
            raise ArithmeticError(f'incorrect factorization of 2^{d}-1')
        primes[d] = fs
    X = field_polynomial(2)
    expected = {(26, 56, 793): (15, 14, 1178), (25, 535, 610): (12, 12, 1196)}
    checked = set()
    used_degrees = set()
    for record in archive['polynomials']:
        interior = tuple(record['interior'])
        if interior in checked or interior not in expected:
            raise ArithmeticError('unrecognized or duplicate support')
        checked.add(interior)
        taps = (0, *interior, 1229)
        mask = sum(1 << t for t in taps)
        derivative = sum(1 << (t-1) for t in taps if t & 1)
        if (tuple(sorted(set(taps))) != taps or gcd(*taps) != 1 or not is_sidon(taps)
                or poly_gcd(mask, derivative) != 1):
            raise ArithmeticError('invalid support or repeated factor')
        combined = field_polynomial(1)
        orders = []
        primitive_degrees = []
        for raw, raw_order in record['factors']:
            p = field_polynomial(int(raw, 16))
            d = p.degree()
            used_degrees.add(d)
            fs = primes[d]
            h = int(raw_order)
            if (X.pow_mod(1 << d, p) != X or any(
                    ((X.pow_mod(1 << (d//ell), p) + X).gcd(p)).degree() > 0
                    for ell in prime_divisors(d))):
                raise ArithmeticError(f'reducible factor {raw}')
            if (h < 1 or ((1 << d)-1) % h or X.pow_mod(h, p) != 1
                    or any(h % ell == 0 and X.pow_mod(h//ell, p) == 1 for ell in fs)):
                raise ArithmeticError(f'incorrect order at factor {raw}')
            if h == (1 << d)-1:
                primitive_degrees.append(d)
            elif (d, ((1 << d)-1)//h) != (46, 3):
                raise ArithmeticError('unexpected nonprimitive factor')
            orders.append(h)
            combined *= p
        period = lcm(*orders)
        if (combined != field_polynomial(mask) or str(period) != record['period']
                or (len(orders), len(primitive_degrees), period.bit_length()) != expected[interior]
                or not {2, 3, 5, 7, 11, 13, 17, 19}.issubset(primitive_degrees)):
            raise ArithmeticError('incorrect polynomial product or period')
        print(1229, interior, 'primitive degrees', primitive_degrees, 'period bits', period.bit_length())
    if checked != set(expected) or used_degrees != set(primes):
        raise ArithmeticError('incomplete factor certificate')


if __name__ == '__main__':
    ranges()
    degree_1229_prescriptions()
    large_witnesses()
