"""Check the twisted order constant, small examples and both large pentanomials.

Run with python-flint. All analytic inequalities below use Arb enclosures.
"""
import json
from math import gcd

from flint import arb, arb_poly, ctx

from check_translation_lift_orders import (DATA, X, check_factors, cyclotomic_form,
                                           orbit_degrees)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def alphabets(limit):
    """Count signed ternary-place vectors by sum cost and balanced cost."""
    parts = []
    d = 1
    while d <= limit:
        parts.append(d)
        d *= 3
    simple = [1]+[0]*limit
    for d in parts:
        for i in range(d, limit+1):
            simple[i] += simple[i-d]
        for i in range(limit, d-1, -1):
            simple[i] += simple[i-d]
    # Fix exactly the coordinates with strictly positive coefficients.
    balanced = [0]*(limit+1)
    for mask in range(1 << len(parts)):
        mandatory = sum(d for i, d in enumerate(parts) if mask >> i & 1)
        if mandatory > limit:
            continue
        positive = [1]*(limit+1)
        negative = [1]*(limit+1)
        for i, d in enumerate(parts):
            counts = positive if mask >> i & 1 else negative
            for j in range(d, limit+1):
                counts[j] += counts[j-d]
        for j in range(mandatory, limit+1):
            balanced[j] += positive[j-mandatory]*negative[j]
    for j in range(limit, 0, -1):
        balanced[j] -= balanced[j-1]
    return simple, balanced


def enumerate_products(p, tables):
    """Check the divisor recursions by evaluating the two projections."""
    n = p-1
    m = n//2
    frob = {pow(-2, j, p): 1 << j for j in range(n)}
    f = cyclotomic_form(p)
    total = 0
    for sign, table in zip((-1, 1), tables, strict=True):
        budget = m-1 if sign == -1 else (m-1)//2
        group = (1 << m)-sign
        root = X.pow_mod((1 << m)+sign, f)
        isolated = {}
        products = [(0, 0)]
        for j in range(1, 2*budget**2+1, 2):
            if j % 3 == 0:
                continue
            phi = sum(gcd(i, j) == 1 for i in range(1, j+1))
            if phi > budget:
                continue
            local = [(0, 0, 0)]
            d = 1
            earlier = 0
            while d*phi <= budget:
                exponent = frob[(d*j) % p]
                for v in range(1, j):
                    if j % v == 0:
                        orientation = -1 if sign == -1 and (j//v) % 3 == 2 else 1
                        exponent -= orientation*isolated[d, v]
                isolated[d, j] = exponent % group
                if sign == 1:
                    exponent += 2*earlier
                    earlier = (earlier+exponent) % group
                updated = []
                bound = budget//(d*phi)
                for pos, neg, power in local:
                    for k in range(-bound, bound+1):
                        a, b = pos+d*max(k, 0), neg+d*max(-k, 0)
                        cost = a+b if sign == -1 else max(a, b)
                        if cost*phi <= budget:
                            updated.append((a, b, (power+k*exponent) % group))
                local = updated
                d *= 3
            choices = [((a+b if sign == -1 else max(a, b)), e) for a, b, e in local]
            counts = [0]*(budget//phi+1)
            for cost, _ in choices:
                counts[cost] += 1
            require(counts == table[:len(counts)], "local cost mismatch")
            products = [(h+c*phi, (e+t) % group) for h, e in products
                        for c, t in choices if h+c*phi <= budget]
        values = {tuple(root.pow_mod(e, f)) for _, e in products}
        require(len(values) == len(products), f"collision at conductor {p}")
        total += len(values)
    return total


def audit():
    ctx.prec = 96
    r = 1 << 70
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
    density = arb(1)/3
    for p in primes:
        require(all(p % i for i in range(2, p)), "composite sieve parameter")
        density *= 1+arb(1)/(p*(p-1))
    limit = 16384
    error = arb(8*3**len(primes)*8000*160)/r
    require(error < arb(2)/10**6, "counting error")
    delta = arb(1)/100000
    require(16*limit < r*delta**2/2, "variance margin")
    tables = alphabets(limit)
    conductors = [p for p in range(5, 62, 2) if orbit_degrees(p) == {p-1: 1}]
    products = sum(enumerate_products(p, tables) for p in conductors)
    require(len(conductors) == 9, "small-conductor count")
    print(products, "products at", len(conductors), "conductors", flush=True)
    lower = arb(0)
    rows = [(16521, 82598, 165156, 16515), (17819, 89085, 178128, 17812)]
    for counts, (scale, ceiling, floor, target) in zip(tables, rows, strict=True):
        require(min(counts) >= 0 and counts[0] == 1 and sum(counts) < 2**160,
                "invalid alphabet size")
        tau = arb(scale)/10000
        bound = arb(target)/10000
        f = arb_poly(counts)
        derivative = f.derivative()
        entropy = mean = arb(0)
        for i in range(1, 8001):
            t = arb(i*i)/4000000
            x = (-t).exp()
            z = f(x)
            e = t*x*derivative(x)/z
            width = arb(2*i-1)/4000000
            mean += width*e
            entropy += width*(e+z.log())
        mean *= density/tau
        entropy *= density/tau
        print("scale", tau, "mean", mean, "entropy", entropy, flush=True)
        require(mean < arb(ceiling)/100000 and entropy > arb(floor)/100000, "bin table")
        require(mean+error+delta < tau/2 and entropy-error > bound, "bin bound")
        lower += (bound-delta)*(arb(2).sqrt() if counts is tables[0] else 1)
    lower -= 2*arb(2).log()/r
    require(lower > arb(2910)/1000*(2+arb(2)/r**2).sqrt(), "natural log bound")
    require(lower > arb(5939)/1000*arb(2).log(), "binary log bound")
    orders = json.loads(DATA.read_text())["torus_prime_minus_one"]
    for k in (141, 191):
        n = 2**k+4
        factors = orders[str(k)]
        check_factors(factors, n)
        require(pow(-2, n, n+1) == 1 and all(pow(-2, n//v, n+1) != 1 for v in factors),
                "wrong modular order")
        print("k =", k, "binary log exceeds", (5939 << ((k-1)//2))//1000)


if __name__ == "__main__":
    audit()
