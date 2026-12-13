"""Test the signed-mask bound by enumerating doubling cosets for small primes."""

from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def masks(orbit, p, copies):
    # Digit at position i depends on the preceding fractional part.
    digits = [int(p < 6*x < 2*p) - int(4*p < 6*x < 5*p)
              for x in orbit[-1:] + orbit[:-1]] * copies
    n = len(digits)
    group = (1 << n)-1
    positive = digits.count(1)
    negative = digits.count(-1)
    sign = 1 if positive >= negative else -1
    moves = abs(positive-negative)//2
    starts = [i for i in range(n) if digits[i] == -sign
              and digits[(i+2) % n] == sign]
    for i in starts[:moves]:
        assert digits[(i+1) % n] == 0
        digits[i] = 0
        digits[(i+1) % n] = digits[(i+2) % n] = -sign
    a, b = (int(''.join('1' if x == s else '0' for x in digits), 2)
            for s in (1, -1))
    assert (a-b) % group == orbit[0]*(group//p)
    assert gcd(a-b, group) == group//p and not a & b
    assert a.bit_count()+b.bit_count() == positive+negative
    return min(a, b) > 0 and abs(a.bit_count()-b.bit_count()) <= 1


def check(p):
    seen = set()
    total = 0
    found = False
    for j in range(1, p):
        if j in seen:
            continue
        orbit = []
        x = j
        while x not in seen:
            seen.add(x)
            orbit.append(x)
            x = 2*x % p
        assert x == j
        d = len(orbit)
        target = d//3 if d % 6 == 1 else (d+2)//3
        w = sum(p < 3*x < 2*p for x in orbit)
        total += w*d
        if w <= target and not found:
            found = all(masks(orbit, p, copies) for copies in (1, 2, 3))
    assert total == d*sum(p < 3*x < 2*p for x in range(1, p))
    return d, found


if __name__ == '__main__':
    failures = []
    count = 0
    for p in range(5, 10001, 2):
        if prime(p):
            d, found = check(p)
            count += 1
            if not found:
                failures.append((p, d))
    assert count == 1227
    assert failures == [(7, 3), (79, 39), (103, 51), (223, 37), (439, 73), (919, 153)]
    print(count, failures)
