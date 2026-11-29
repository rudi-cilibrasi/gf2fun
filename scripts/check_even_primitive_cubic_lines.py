"""Verify prescribed subtraces in even binary degrees and small-field cubic twists.

Run with uv run --no-project --with python-flint==0.9.0 python <this script>.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from flint import fmpz, fq_default_ctx

from check_primitive_cubic_lines import require, trial_bound


def certify_degrees():
    candidates = bytearray([1]) * 65536
    candidates[:2] = bytes(2)
    for p in range(2, 256):
        if candidates[p]:
            candidates[p*p::p] = bytes(len(candidates[p*p::p]))
    trial_primes = [p for p in range(3, 65536) if candidates[p]]
    require(sum(p < 256 for p in trial_primes) == 53, "wrong small-prime count")
    # omega(2^(3n)-1) < 53+3n/8 gives 3*2^omega*sqrt(q) < q-1 for n>=448.
    require((1 << 448)-1 > 3*(1 << (448//2+53+3*448//8)), "wrong large-degree cutoff")
    direct = []
    secondary = []
    for n in range(2, 448, 2):
        q = 1 << n
        root = isqrt(q)
        relative = q*q + q + 1
        order = q**3 - 1
        omega = trial_bound(order, trial_primes)
        if q-1 > 3*root*((1 << omega)-1):
            continue
        factors = fmpz(order).factor()
        require(all(fmpz(p).is_prime() for p, _ in factors), "composite factor")
        product = 1
        for p, v in factors:
            product *= int(p)**v
        require(product == order, "incomplete direct factorization")
        primes = [int(p) for p, _ in factors]

        def error(d):
            return root + 2 if relative % d == 0 else 3*root

        # Sieve with exact noncube indicator, taking first-order failures for the rest.
        delta = 1-sum(Fraction(1, p) for p in primes if p != 3)
        require(delta > 0, "nonpositive sieve density")
        lower = delta*(q-1-error(3)) - sum(
            (1-Fraction(1, p))*(error(p)+error(3*p)) for p in primes if p != 3
        )
        if lower > 0:
            secondary.append(n)
        else:
            direct.append(n)
    require(secondary == [10, 12, 14, 16, 20, 24], "wrong direct-sieve degrees")
    require(direct == [2, 4, 6, 8], "wrong remaining degrees")
    return direct


def check_small(n):
    q = 1 << n
    relative = q*q+q+1
    order = q**3-1
    field = fq_default_ctx(2, 3*n, "x")
    primes = [int(p) for p, _ in fmpz(order).factor()]
    for mask in range(2, order+1):
        g = field([(mask >> i) & 1 for i in range(mask.bit_length())])
        if all(g**(order//p) != 1 for p in primes):
            break
    else:
        raise ArithmeticError("no primitive generator")
    base = g**relative
    logs = {base**i: i for i in range(q-1)}
    scalars = [field(0), *logs]
    three_part = 1
    while (q-1) % (3*three_part) == 0:
        three_part *= 3
    gamma = base**((q-1)//three_part)
    require(gamma**three_part == 1 and gamma**(three_part//3) != 1, "wrong twist")
    roots = {}
    for k in scalars:
        roots.setdefault(k**3, []).append(k)

    def subtrace(y):
        t = y**q
        return y*t + t*t**q + t**q*y

    e = None
    for i in range(1, order):
        v = g**i
        y = v+v**q
        if y == 0:
            continue
        if e is None:
            if subtrace(y) != 0:
                e = y
        elif y/e not in logs:
            f = y
            break
    else:
        raise ArithmeticError("no trace-zero basis")

    generators = []
    removed = 0
    fibres = Counter()
    successful = Counter()
    for y in [e, *(t*e+f for t in scalars)]:
        require(y+y**q+y**(q*q) == 0, "wrong trace-zero line")
        h = subtrace(y)
        if h == 0:
            removed += 1
            continue
        z = y*y/h
        norm = z**relative
        require(z**3+z == norm and norm in logs, "wrong normalized cubic")
        rel = all(z**(order//p) != 1 for p in primes if relative % p == 0)
        if rel:
            generators.append(logs[norm])
        for k in roots.get(y**relative/gamma, []):
            w = k*k/h
            b = w**(q//2)
            x = z**(q**3//2)
            require(b*b == w and x**3+x == gamma*b**3, "wrong twist equation")
            fibres[b] += 1
            absolute = all(x**(order//p) != 1 for p in primes)
            prime_to_three = all(y**(order//p) != 1 for p in primes if relative//3 % p == 0)
            primitive_b = gcd(logs[b], q-1) == 1
            require(not primitive_b or absolute == prime_to_three, "wrong 3-primary criterion")
            if primitive_b and absolute:
                successful[b] += 1
    require(removed == 2, "wrong number of zero-subtrace eigenlines")
    counts = [sum(gcd(e+3*i, q-1) == 1 for e in generators) for i in range(q-1)]
    require(all(c % 3 == 0 for c in counts), "wrong normalized multiplicity")
    split = {t**3+t for t in scalars}
    require(all(fibres[b] == 3*int(gamma*b**3 not in split) for b in logs),
            "wrong number of rational points in a twisted cubic fibre")
    require(all(v == 3 for v in successful.values()), "wrong primitive multiplicity")
    # An independent exhaustive search in the two smallest full fields.
    if n <= 4:
        seen = Counter()
        twisted_coefficients = set()
        for j in range(1, order):
            if gcd(j, order) != 1:
                continue
            x = g**j
            if x+x**q+x**(q*q) != 0:
                continue
            a = subtrace(x)
            seen[a] += 1
            if a == 1:
                for b in roots.get((x**3+x)/gamma, []):
                    if gcd(logs[b], q-1) == 1:
                        twisted_coefficients.add(b)
        require(all(seen[base**(2*i)] == v for i, v in enumerate(counts)),
                "independent absolute count mismatch")
        require(set(successful) == twisted_coefficients, "independent twist count mismatch")
    return min(counts)//3, max(counts)//3, len(successful)


if __name__ == "__main__":
    for n in certify_degrees():
        lo, hi, twist = check_small(n)
        reference = {2: (0, 0, 0), 4: (3, 4, 4), 6: (6, 12, 6), 8: (33, 48, 48)}
        require((lo, hi, twist) == reference[n], "incorrect primitive cubic counts")
        print(f"n={n}: {lo} to {hi} primitive cubics per prescribed subtrace; "
              f"{twist} primitive coefficients on the fixed twist")
