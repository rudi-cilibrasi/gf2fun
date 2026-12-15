"""Check the one-map return theorem, including small field searches and splitting.

Call recover(w, f, C, returns) with (unit, positive signed return time)
pairs. An unresolved block raises ArithmeticError. No minimality is needed.
"""
from collections import Counter
from math import comb, gcd, isqrt, lcm, prod

from flint import fmpz

from check_1229_eleven_maps import (
    C, GROUP, J, PRIMES, STEP, check_known_order, irreducible, modulus, polynomial,
    require, signed_key,
)


def bounds():
    cap = C//(STEP*J)
    b = isqrt(cap-1)+1
    require(STEP == 2458 and J == 7369119699702191810689 and J**13 > C,
            "prime floor and prime count")
    require(1229 == STEP//2 and fmpz(1229).is_prime(), "prime degree")
    require((b-1)**2 < cap <= b*b and 2*b < 2**431, "split search")
    require(STEP**8 > STEP*J > STEP**7, "nine distinct primes")
    require(comb(12, 2)*2**128 < STEP**12 and 1000*66 < 27*STEP, "failure bounds")
    print("At most", 2*b, "signed classes per bounded search.")


def search(w, f, n, a, cap, *, budget):
    """Find any signed return up to cap. None certifies exhaustive absence."""
    require(n > 1 and w != 1 and w.pow_mod(n, f) == 1, "projection")
    require(gcd(a, n) == 1 and cap >= 1, "search input")
    b = isqrt(cap-1)+1
    if 2*b > budget:
        raise RuntimeError("insufficient budget")
    baby = {}
    for i in range(b):
        key = signed_key(w, f, n, pow(a, i, n))[0]
        baby[key] = i
    for j in range(1, b+1):
        key = signed_key(w, f, n, pow(a, b*j, n))[0]
        if key in baby:
            m = b*j-baby[key]
            if m <= cap:
                return m
    return None


def refine(blocks, value):
    """Keep every prime power intact, even for a partial gcd."""
    out = []
    for b in blocks:
        c = gcd(value, b)
        while gcd(b//c, c) > 1:
            c = gcd(b, c*c)
        out.extend(d for d in (c, b//c) if d > 1)
    return out


def split(g, returns):
    blocks = [g]
    for a, m in returns:
        for ell in (2, 1229):
            t = STEP*m
            require(pow(a, t, g) == 1, "missing return")
            while t % ell == 0:
                t //= ell
                z = pow(a, t, g)
                for root in ((1, -1) if ell == 2 else (1 << j for j in range(1229))):
                    blocks = refine(blocks, z-root)
    require(prod(blocks) == g, "lost factor")
    return sorted(blocks)


def prime_power(b):
    for e in range(1, 13):
        p = int(fmpz(b).root(e))
        if p**e == b and fmpz(p).is_prime():
            return p, e
    raise ArithmeticError("unresolved block")


def recover(w, f, n, returns):
    returns = list(returns)
    require(w != 1 and returns and gcd(n, 2) == 1, "inputs")
    g = n
    for a, m in returns:
        require(m > 0 and gcd(a, n) == 1, "invalid map or time")
        g = gcd(g, pow(a, STEP*m, g)-1)
    require(g > 1 and w.pow_mod(g, f) == 1, "not a common multiple")
    factors = [prime_power(b) for b in split(g, returns)]
    d = g
    for p, e in factors:
        for _ in range(e):
            if w.pow_mod(d//p, f) != 1:
                break
            d //= p
    require(w.pow_mod(d, f) == 1 and all(
        d % p or w.pow_mod(d//p, f) != 1 for p, _ in factors), "order verification")
    return d


def label_counts(p, m):
    # Both control primes have v_2(p-1) = v_1229(p-1) = 1.
    labels = {s*pow(2, j, p) % p: (s, j) for s in (-1, 1) for j in range(1229)}
    require(len(labels) == STEP and gcd(m//STEP, STEP) == 1, "control labels")
    return Counter(labels[pow(a, m//STEP, p)] for a in range(1, p))


def controls():
    p, q = PRIMES[:2]
    n = p*q
    f = modulus(1229, (27, 50, 77))
    require(irreducible(f), "field")
    check_known_order(f)
    x = polynomial(2)
    w = x.pow_mod(GROUP//p, f)
    require(search(w, f, n, 15, 14, budget=8) is None, "early return")
    require(search(w, f, n, 15, 15, budget=8) == 15, "last return")
    require(recover(w, f, n, [(15, 15)]) == p, "proper part")
    v = x.pow_mod(GROUP//n, f)
    require(search(v, f, n, 15, 19, budget=10) is None, "full order shortcut")
    m = lcm(p-1, q-1)
    left, right = label_counts(p, m), label_counts(q, m)
    same = sum(count*right[key] for key, count in left.items())
    require(same*STEP == (p-1)*(q-1), "exact pair failure rate")
    print(same, "indistinguishable pairs among", (p-1)*(q-1))
    require(split(n, [(2, m)]) == [n], "deliberate failure")
    require(split(n, [(15, m)]) == [p, q], "pair split")
    require(recover(v, f, n, [(15, m)]) == n, "nonminimal return")
    require(recover(w, f, n, [(15, m)]) == p, "extra prime")
    require(split(p*p*q, [(15, m*p)]) == sorted([p*p, q]), "repeated prime")
    require(sorted(refine([p*p*q], p)) == sorted([p*p, q]), "partial gcd")
    require(prime_power(p*p) == (p, 2), "square root")
    print("Signed searches, nonminimal returns, extra factors and repeated primes passed.")


if __name__ == "__main__":
    bounds()
    controls()
