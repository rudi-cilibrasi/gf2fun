"""Exhaustive checks for the signed-window theorem in odd degree."""
from math import isqrt

from check_1229_signed_windows import check_windows


def prime(p):
    return p >= 2 and all(p % i for i in range(2,isqrt(p)+1))


def order(x, p):
    t, y = 1, x % p
    while y != 1:
        y = y*x % p
        t += 1
    return t


def exceptional(d):
    p = 2*d+1
    return prime(p) and order(2,p) == d


def limit(n):
    return max([(n-1)//3] + [n//d*((d+1)//3) for d in range(3,n+1,2)
                             if n % d == 0 and exceptional(d)])


def check_spectra():
    from flint import nmod_poly
    modulus = 1000000007
    count = 0
    for p in range(5,10001,2):
        if not prime(p):
            continue
        d = order(2,p)
        if d % 2 == 0:
            continue
        h = {pow(2,i,p) for i in range(d)}
        g = next(x for x in range(2,p) if order(x,p) == p-1)
        a = (p-1)//(2*d)
        w = [sum(p < 3*(x*pow(g,i,p) % p) < 2*p for x in h) for i in range(a)]
        assert (3*min(w) >= d) == (a == 1)
        assert (len(set(w)) == 1) == (a == 1)
        if a == 1:
            assert w == [(d+1)//3]
        poly = nmod_poly(w, modulus)
        period = nmod_poly([-1]+[0]*(a-1)+[1], modulus)
        assert poly.gcd(period).degree() == 0
        count += 1
    print("Odd-order primes with nonsingular circulant", count)


def check_degree(n):
    M = (1 << n)-1
    bound = limit(n)
    assert 11*bound <= 4*n
    if prime(n):
        assert (bound+1)//2 <= (n+1)//6
    # Generate every cyclic nonadjacent form once, checking coverage.
    weights = bytearray([255])*M
    for mask in range(1,1 << n):
        if mask & (mask << 1 | mask >> (n-1)):
            continue
        word = [(mask >> i) & 1 for i in range(n)]
        if sum(word) <= bound:
            check_windows(word)
        t = mask
        while True:
            residue = (mask-2*t) % M
            assert residue and weights[residue] == 255
            weights[residue] = mask.bit_count()
            if not t:
                break
            t = (t-1) & mask
    assert weights.count(255) == 1
    # A step in either direction cannot lower weight by more than one.
    assert weights[1] == weights[-1] == 1
    assert all(weights[2*i % M] == weights[i] for i in range(1,M))
    assert all(abs(weights[i]-weights[i-1]) <= 1 for i in range(2,M))
    full = [t for t in range(3,M,2) if M % t == 0 and order(2,t) == n]
    worst = max((min(weights[t::t]) for t in full), default=0)
    assert worst <= bound
    if any(n % d == 0 and exceptional(d) for d in range(3,n+1,2)):
        assert worst == bound
    print(n, len(full), worst, bound)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    check_spectra()
    for degree in range(5,24,2):
        check_degree(degree)
    assert next(d for d in range(5,12,2) if exceptional(d)) == 11
    for n in range(11,10000,22):
        assert limit(n)*11 == 4*n
