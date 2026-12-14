"""Check the uniform additive-six bound and the 2/11 and 4/23 tests."""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path

from flint import arb, acb, ctx
from check_prime_sixth_exterior import prime

DATA = Path(__file__).resolve().parents[1]/"data"
L = 384


def envelope(filename="exterior-imbalance.json"):
    scale, x, u, v = json.loads((DATA/filename).read_text())
    assert scale > 0 and all(len(row) == L for row in [x, u, v])
    assert sum(x)*100000 < -5499*L*scale
    for i in range(L):
        def pos(j):
            return 64 <= (4**j*i) % L < 128

        negative = 256 <= i < 320
        f = int(pos(0))-int(negative)
        for k, first in enumerate((304, 316, 319), 1):
            assert (negative and all(pos(j) for j in range(1, k+1))) == (first <= i < 320)
            f -= 2*(first <= i < 320)
            assert -4**k+sum(4**j for j in range(k)) == -1-2*sum(4**j for j in range(k))
        # Both endpoints on each half cell. Potentials may jump at cell boundaries.
        for side in (0, 1):
            j = (2*i+side) % L
            for t, target in [(side, u[j]), (side+1, v[j])]:
                assert ((2-t)*(x[i]-u[i])+t*(x[(i+1) % L]-v[i])+2*target >= 2*scale*f)
    return x, scale


def max_partition(points):
    # Polar order on the closed upper half plane.
    def order(z):
        x, y = z
        if y == 0:
            return (0 if x >= 0 else 2, 0)
        return (1, F(-x, y))
    sx, sy = map(sum, zip(*points))
    a = b = 0
    best = sx*sx+sy*sy
    for x, y in sorted(points, key=order):
        a += x
        b += y
        best = max(best, a*a+b*b+(sx-a)**2+(sy-b)**2)
    return best


def folded(x, scale):
    ctx.prec = 128
    roots = [acb(0, -2*arb.pi()*k/L).exp() for k in range(L)]
    h = [(arb.pi()*k/L).sin()**2 for k in range(L)]
    b = [h[k]*sum(x[j]*roots[j*k % L] for j in range(L))/(scale*L) for k in range(L)]
    for t in range(L):
        if gcd(t, L) == 1:
            assert abs(sum(b[t*k % L].real/h[k] for k in range(1, L))) < 200
    # After seven doublings the index is periodic with period two.
    for k in range(1, L//2, 2):
        part = sum(b[(k << j) % L]/4**j for j in range(7))
        tail = (b[(k << 7) % L]+b[(k << 8) % L]/4)*16/(15*4**7)
        yield 2*(part+tail)/h[k]


def fourier():
    rounded = []
    den = 10**8
    for z in folded(*envelope()):
        row = []
        for t in (z.real, abs(z.imag)):
            r = round(float(t*den))
            assert abs(t*den-r) < 1
            row.append(r)
        rounded.append(row)
    best = max_partition(rounded)
    assert 1000*best < 2697*den**2 and (arb(best).sqrt()+2*len(rounded))**2*1000 < 2698*den**2
    assert F(5499, 100000)-F(200, 2459**2) > F(5495, 100000)
    assert F(2698, 1000)*F(2459, 2458)/(4*F(5495, 100000)) < F(123, 10)
    for r in (1, 3, 5):
        assert F(r+1, 3)+F(123, 10) < 2*((r+3)//6+6)+1
    assert F(1, 6)+F(13, 2*1229) < F(4, 23)
    print("Squared partition bound before rounding allowance", best/den**2)


def target(d):
    k = min((d+3)//6+6, 2*d//11)
    if d % 3 and d != 11:
        k = min(k, 4*d//23)
    return k


def signed(d, p, j):
    r = j
    a = []
    for _ in range(d):
        a.append(int(p < 6*r < 2*p)-int(4*p < 6*r < 5*p))
        r = 2*r % p
    k = target(d)
    sign = 1 if sum(a) >= 0 else -1
    need = a.count(sign)-k
    for i in range(d):
        if need <= 0:
            break
        if a[i] == -sign and not a[(i+1) % d] and a[(i+2) % d] == sign:
            a[i] = 0
            a[(i+1) % d] = a[(i+2) % d] = -sign
            need -= 1
    if max(a.count(1), a.count(-1)) > k:
        return False
    m = (1 << d)-1
    assert sum(x << ((d-2-i) % d) for i, x in enumerate(a)) % m == j*(m//p)
    return True


def verified_orders(workers):
    table = {int(line.split()[0]): list(map(int, line.split()[1:]))
             for line in (DATA/"cunningham-components.txt").read_text().splitlines()}
    orders = {}
    for d in range(3, 1229, 2):
        factors = [p for t in range(3, d+1, 2) if d % t == 0 for p in table[t]]
        assert prod(factors) == (1 << d)-1
        for p in factors:
            orders.setdefault(p, d)
    with ProcessPoolExecutor(workers) as pool:
        assert all(pool.map(prime, sorted(orders, reverse=True)))
    return orders


def finite(workers):
    orders = verified_orders(workers)
    special = {(37, 223): (637552641, 21234464),
               (73, 439): (78403739033330013185, 56889540933696094216)}
    used = set()
    count = largest = 0
    for p, d in orders.items():
        if d < 7:
            continue
        count += 1
        for j in range(1, min(p, 6)):
            if signed(d, p, j):
                largest = max(largest, j)
                break
        else:
            x, y = special[d, p]
            assert not x & y and max(x.bit_count(), y.bit_count()) <= target(d)
            assert x-y == ((1 << d)-1)//p
            used.add((d, p))
    assert used == set(special) and len(orders) == 2208 and count == 2206
    print(len(orders), "distinct primes,", count, "signed witnesses, largest j", largest)


def sharpness():
    for d, p, w in [(11, 23, 4), (23, 47, 8)]:
        assert pow(2, d, p) == 1 and all(pow(2, i, p) != 1 for i in range(1, d))
        for j in range(1, p):
            assert sum(p < 3*(j*pow(2, i, p) % p) < 2*p for i in range(d)) == w
        assert 2**d-1 > p*2**(d//2)
    for t in (7, 11, 13):
        assert 4*t//5+1 <= 20*t//23
    assert F(4, 5)+F(1, 15) <= F(20, 23)
    # At n=25 check every signed target for order (2^25-1)/31 by cyclic carries.
    m = (2**25-1)//31
    for j in range(1, 31):
        paths = {(a, a, 0, 0) for a in (0, 1)}
        for k in range(25):
            bit = ((j*m) >> k) & 1
            paths = {(start, out, plus+int(d == 1), minus+int(d == -1))
                     for start, borrow, plus, minus in paths for out in (0, 1)
                     if abs(d := bit+borrow-2*out) <= 1}
        assert min(max(p, q) for a, b, p, q in paths if a == b) >= 5
    assert pow(2, 25, m) == 1 and pow(2, 5, m) != 1
    print("Sharpness checks for periods 11 and 23 and degree 25")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    fourier()
    sharpness()
    finite(args.workers)
