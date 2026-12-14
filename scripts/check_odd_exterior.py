"""Finite part and small exhaustive checks of the two-ninths test."""
from math import isqrt


def exceptional():
    degrees = []
    for d in range(5, 10000, 6):
        p = 2*d+1
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        if pow(2, d, p) != 1:
            continue
        if any(d % i == 0 and (pow(2, i, p) == 1 or pow(2, d//i, p) == 1)
               for i in range(2, isqrt(d)+1)):
            continue
        degrees.append(d)
        # The squares of 1,...,d give the orbit once each.
        orbit = {i*i % p for i in range(1, d+1)}
        assert len(orbit) == d
        a = sum(p < 6*x < 2*p for x in orbit)
        b = sum(4*p < 6*x < 5*p for x in orbit)
        assert a+b == (d+1)//3 and 9*max(a,b) <= 2*d
    assert len(degrees) == 246 and max(degrees) == 9995
    print(len(degrees), "exceptional orders below 10000")


def compress(digits):
    n = len(digits)
    p, q = digits.count(1), digits.count(-1)
    if p <= q:
        return digits
    keep = []
    last = next(x for x in reversed(digits) if x)
    for i, x in enumerate(digits):
        last = x or last
        if last == 1:
            keep.append(i)
    length = p-q
    ring = keep*2
    counts = [sum(digits[j] for j in ring[i:i+length]) for i in range(len(keep))]
    peak = max(counts)
    if min(counts) == peak:
        start = next(i for i,j in enumerate(keep) if digits[j] and not digits[keep[i-1]])
        length -= 1
    else:
        start = next(i for i,c in enumerate(counts)
                     if c == peak and counts[(i+1) % len(keep)] < peak)
    selected = ring[start:start+length]
    stop = ring[start+length]
    assert digits[selected[0]] == 1 and digits[stop] == 0
    out = digits.copy()
    carry = False
    for i in selected:
        assert carry or digits[i] == 1
        out[i] = digits[i]-1 if carry else -1
        j = (i+1) % n
        carry = digits[j] != -1
        if not carry:
            out[j] = 0
    assert carry
    out[stop] = 1
    assert out.count(-1) <= out.count(1) == p-peak+1
    return out


def value(digits):
    return sum(x << i for i,x in enumerate(digits)) % ((1 << len(digits))-1)


def check_words(n):
    m = (1 << n)-1
    count = 0
    for v in range(1, m):
        x = v
        digits = [0]*n
        for i in range(n):
            digits[n-2-i] = int(m < 6*x < 2*m)-int(4*m < 6*x < 5*m)
            x = 2*x % m
        if value(digits) != v:
            assert 3*v in (m, 2*m)
            continue
        if sum(digits) < 0:
            digits = [-x for x in digits]
        out = compress(digits)
        w = sum(map(abs, digits))
        assert value(out) == value(digits)
        assert n*max(out.count(1), out.count(-1)) <= n+w*(n-w)
        count += 1
    return count


def check_ranks(n):
    m = (1 << n)-1
    k, u = 2*n//9+1, (n+2)//3
    divisors = {e for e in range(1,m+1) if m % e == 0}
    hits = [set() for _ in range(n//2+1)]
    for a in range(1,m):
        b = m ^ a
        while b:
            if a.bit_count() == b.bit_count():
                hits[a.bit_count()].add((a-b) % m)
            b = (b-1) & (m ^ a)
    for e in divisors:
        multiples = set(range(e,m,e))
        ranks = {r for r,h in enumerate(hits) if h & multiples}
        if all((m//e) % p for p in (3,5)):
            assert (e == m and not ranks) or (e < m and set(range(k,u+1)) <= ranks)
        if ranks:
            assert set(range(min(ranks),u+1)) <= ranks
        if m == 7*e:
            assert min(ranks) == k and max(ranks) == u
    return len(divisors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    exceptional()
    print(sum(check_words(n) for n in range(3,17)), "signed constructions")
    print(sum(check_ranks(n) for n in range(3,14)), "order cases")
