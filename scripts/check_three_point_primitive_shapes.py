"""Check the three-point binomial reduction by direct binary expansion.

The Gray-code scan includes reducible outer polynomials. The final checks
also identify the exceptional undecimated polynomials over the binary field.
Run with Python 3.10 or later; no third-party packages are required.
"""
from collections import Counter


def shifted_power(a, b, i):
    result = 1
    exponent = a * i
    while exponent:
        bit = exponent & -exponent
        result ^= result << bit
        exponent -= bit
    return result << (b * i)


def remainder(poly, modulus):
    while poly.bit_length() >= modulus.bit_length():
        poly ^= modulus << (poly.bit_length() - modulus.bit_length())
    return poly


def multiply(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def power(exponent, modulus):
    value, base = 1, 2
    while exponent:
        if exponent & 1:
            value = remainder(multiply(value, base), modulus)
        base = remainder(multiply(base, base), modulus)
        exponent >>= 1
    return value


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


def irreducible(poly):
    degree = poly.bit_length() - 1
    value = 2
    for i in range(1, degree + 1):
        value = remainder(multiply(value, value), poly)
        if i <= degree // 2 and gcd(value ^ 2, poly) != 1:
            return False
    return value == 2


def composition(a, b, mask):
    value = 0
    for i in range(mask.bit_length()):
        if mask >> i & 1:
            value ^= shifted_power(a, b, i)
    return value


def scan(max_outer=15):
    count = Counter()
    odd_exponents = sum(1 << (i-1) for i in range(1, max_outer+1, 2))
    for a in range(2, 33):
        if a.bit_count() == 1:
            continue
        for b in range(1, 10):
            if (a | b) % 2 == 0:
                continue
            columns = [shifted_power(a, b, i) for i in range(1, max_outer + 1)]
            poly = 1
            for serial in range(1, 1 << max_outer):
                mask = serial ^ (serial >> 1)
                changed = (serial & -serial).bit_length() - 1
                poly ^= columns[changed]
                if mask.bit_count() < 2 or not (mask & odd_exponents):
                    continue
                count["checked"] += 1
                if poly.bit_count() > 5:
                    continue
                count["sparse"] += 1
                assert b == 1
                if a % 2 == 0:
                    assert (a, 2 * mask + 1, poly) == (6, 0xb, 0x280083)
                    count["even_exception"] += 1
                else:
                    assert (a + 1).bit_count() == 1
                    if irreducible(poly):
                        assert a == 3 and mask.bit_length() % 2 == 1
                        degree = poly.bit_length() - 1
                        assert power(((1 << degree) - 1) // 3, poly) == 1
                        count["irreducible_cubes"] += 1
    return count


def main():
    # The even exception has the irreducible factor X^3+X^2+1.
    assert remainder(0x280083, 0xd) == 0 and irreducible(0xd)
    # The odd exception really can be irreducible: h=X(1+X)^3 and
    # M=1+Y+Y^3 give the degree-12 polynomial of exact index three.
    poly = 0x1807
    order = 1365
    assert poly == 1 ^ shifted_power(3, 1, 1) ^ shifted_power(3, 1, 3)
    assert irreducible(poly) and power(order, poly) == 1
    assert order == 3 * 5 * 7 * 13
    assert all(power(order // p, poly) != 1 for p in (3, 5, 7, 13))
    # The exceptional small adjacent chart and the two primitive outputs.
    quartics = [m for m in range(17, 32, 2) if irreducible(m)]
    controls = [composition(1, 3, m) for m in quartics]
    assert [f.bit_count() for f in controls] == [5, 5, 9]
    assert not any(irreducible(f) for f in controls)
    for a, b, mask, expected, primes in (
            (2, 1, 0xb, 0x2a3, (7, 73)),
            (1, 2, 0x19, 0x12c1, (3, 5, 7, 13))):
        poly = composition(a, b, mask)
        assert poly == expected and irreducible(poly)
        group = (1 << (poly.bit_length() - 1)) - 1
        leftover = group
        for prime in primes:
            assert power(group // prime, poly) != 1
            while leftover % prime == 0:
                leftover //= prime
        assert leftover == 1
    counts = scan()
    assert counts == {"checked": 6200080, "sparse": 13, "even_exception": 1,
                      "irreducible_cubes": 1}
    print(dict(counts))

    # Include the remaining adjacent charts. For even outer degree the proof
    # permits two standard seed masks and the directly tested quartic at b=3.
    total = 0
    for b in range(3, 18):
        columns = [shifted_power(1, b, i) for i in range(1, 17)]
        value = 1
        for serial in range(1, 1 << 16):
            word = serial ^ (serial >> 1)
            value ^= columns[(serial & -serial).bit_length() - 1]
            if (word.bit_length() % 2 or word.bit_count() < 2 or
                    not word & 0x5555 or value.bit_count() > 5):
                continue
            mask = 2 * word + 1
            if mask in (0x7, 0x13) or not irreducible(mask):
                continue
            total += 1
            assert (b, mask, value) == (3, 0x19, 0x10e01)
    assert total == 1
    print("Even adjacent charts through outer degree 16: sole extra row at b=3.")


if __name__ == '__main__':
    main()
