"""Count half-field coincidences of the q=256 descent map at every dyadic level."""

from math import factorial


# Each mask describes a binary polynomial in increasing coefficient order.
# Enumerating the complete multiplicative cycle below also verifies the fields.
MODULI = (0x3, 0x7, 0xB, 0x13, 0x25, 0x43, 0x83, 0x11D,
          0x211, 0x409, 0x805, 0x1053, 0x201B, 0x402B, 0x8003, 0x1002D)


def count_pairs(degree, modulus):
    """Count distinct ordered pairs, and pairs exchanged over the half field."""
    size = 1 << degree
    period = size - 1
    powers = []
    seen = bytearray(size)
    value = 1
    for _ in range(period):
        if seen[value]:
            raise ArithmeticError("short multiplicative cycle")
        seen[value] = 1
        powers.append(value)
        value <<= 1
        if value & size:
            value ^= modulus
    if value != 1 or seen[0]:
        raise ArithmeticError("invalid field polynomial")

    half = bytearray(size)
    if degree % 2 == 0:
        half[0] = 1
        for v in powers[::(1 << (degree // 2)) + 1]:
            half[v] = 1
    multiplicities = bytearray(size)
    ordered = twisted = 0
    for j, x in enumerate(powers):
        image = (powers[4*j % period] ^ powers[3*j % period] ^ 1
                 ^ powers[-j % period] ^ powers[-2*j % period])
        ordered += 2 * multiplicities[image]
        multiplicities[image] += 1
        if half[image] and not half[x]:
            twisted += 1
    return ordered, twisted


def power_sums(coefficients, length):
    """Newton sums of the reciprocal roots of a constant-one polynomial."""
    sums = [0]
    for n in range(1, length + 1):
        s = -sum(coefficients[i]*sums[n-i] for i in range(1, min(n, len(coefficients))))
        if n < len(coefficients):
            s -= n*coefficients[n]
        sums.append(s)
    return sums


def weil_numerator(counts, genus_bound):
    traces = [0] + [(1 << n) + 1 - count for n, count in enumerate(counts, 1)]
    coefficients = [1]
    for n in range(1, genus_bound + 1):
        total = -sum(coefficients[n-j]*traces[j] for j in range(1, n+1))
        c, remainder = divmod(total, n)
        if remainder:
            raise ArithmeticError("nonintegral zeta coefficient")
        coefficients.append(c)
    candidates = []
    for g in range(genus_bound + 1):
        candidate = coefficients[:g+1] + [(1 << i)*coefficients[g-i] for i in range(1, g+1)]
        if power_sums(candidate, len(counts)) == traces:
            candidates.append(candidate)
    if len(candidates) != 1:
        raise ArithmeticError("point counts do not determine the zeta function")
    return candidates[0]


def main():
    pairs = [count_pairs(n, p) for n, p in enumerate(MODULI, 1)]
    ordered = [ordinary + 5 for ordinary, _ in pairs]
    unordered = []
    for m in range(1, len(pairs)//2 + 1):
        value, remainder = divmod(pairs[m-1][0] + pairs[2*m-1][1], 2)
        if remainder:
            raise ArithmeticError("invalid unordered pair count")
        unordered.append(value + 4)
    d = weil_numerator(ordered, 15)
    b = weil_numerator(unordered, 6)
    if b != [1, 1, 2, 2, 4, 4, 8] or d != [
            1, 2, 2, 2, 7, 10, 14, 14, 24, 28, 48, 56, 112, 160, 224, 128, 256, 512, 512]:
        raise ArithmeticError("unexpected zeta numerator")
    sd, sb = power_sums(d, 256), power_sums(b, 256)
    expected = {8: 10, 16: 2080, 32: 67111120, 64: 144115187979034576}
    for m in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        targets, remainder = divmod((1 << m) - 2 + sd[m] - 2*sb[m], 2*m)
        if remainder or (m in expected and targets != expected[m]):
            raise ArithmeticError("incorrect coincidence count")
        print(f"Degree {2*m}: {targets:,} exceptional irreducibles.")

    group_order = factorial(6)
    boundary = group_order//2 + group_order//24
    twice_genus = 2 - 2*group_order + 4*(group_order//2) + 38*(group_order//24)
    m = 32
    denominator = 2*factorial(4)*m
    lower = -(-((1 << m) + 1 - twice_genus*(1 << (m//2)) - boundary) // denominator)
    if twice_genus != 1142 or lower != 2747478:
        raise ArithmeticError("incorrect direct-fibre bound")
    print(f"At least {lower:,} degree-64 inputs reduce directly in their own fibre.")

    genus = 0
    for adjoining, sheet_degree in ((5, 5), (4, 20), (3, 60), (2, 120)):
        genus = adjoining*genus + (adjoining-1)*(sheet_degree-1)
    twice_genus = 2 + 255*(2*genus-2) + 254*2*factorial(6)
    for d, expected_scales in ((48, 318241741571), (64, 25601867774925571)):
        half = 1 << (d//2)
        rational = half**2 + 1 - twice_genus*half
        scales = (rational + 719)//720 - 2552 - 3060*half
        if scales != expected_scales:
            raise ArithmeticError("incorrect uniform affine-replacement bound")
        print(f"Degree {d}: at least {scales:,} affine replacements for each exceptional input.")


if __name__ == "__main__":
    main()
