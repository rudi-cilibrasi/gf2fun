"""Order lower bounds from exact Eisenstein annihilators, using python-flint."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

from flint import arb, ctx, fmpz, nmod_poly

from check_elliptic_pentanomial_order import check_integer_order, sum_squares, unrestricted_pairs


def norm_shells(limit):
    """Signed base-three descriptions by maximum of positive and negative costs."""
    parts = [1]*(limit+1)
    powers = []
    j = 1
    while j <= limit:
        powers.append(j)
        for i in range(j, limit+1):
            parts[i] += parts[i-j]
        j *= 3
    out = [x*x for x in parts]
    for j in powers+[1]:
        for i in range(limit, j-1, -1):
            out[i] -= out[i-j]
    assert min(out) > 0
    return out


def costs(limit):
    """Enumerate ideals prime to six of norm at most 4*limit, by totient."""
    norm, relative = Counter(), Counter()
    bound = 4*limit
    primes = [[] for _ in range(bound+1)]
    for p in range(2, bound+1):
        if not primes[p]:
            for i in range(p, bound+1, p):
                primes[i].append(p)
    for a in range(1, isqrt(4*bound//3)+1):
        for b in range(a):
            m = a*a-a*b+b*b
            if m > bound or gcd(m, 6) != 1:
                continue
            phi = m
            for p in primes[m]:
                if p % 3 == 2:
                    assert a % p == b % p == 0
                    phi = phi//(p*p)*(p*p-1)
                else:
                    phi = phi//p*(p-1)
                    if a % p == b % p == 0:
                        phi = phi//p*(p-1)
            if phi > limit:
                continue
            norm[phi] += 1
            c, degree = phi, m
            while c <= limit:
                assert degree <= bound
                relative[c] += 1
                c, degree = 3*c, 3*degree
    return norm, relative


def count_mod(shells, counts, prime):
    """Return the cumulative Euler product by Newton iteration modulo prime."""
    limit = len(shells)-1
    f = nmod_poly([x % prime for x in shells], prime)
    df = f.derivative().mul_low(f.inverse_series_trunc(limit), limit)
    terms = [int(df[i]) for i in range(limit)]
    derivative = [0]*limit
    for c, multiplicity in counts.items():
        for j in range(1, limit//c+1):
            derivative[j*c-1] += multiplicity*c*terms[j-1]
    logarithm = nmod_poly(derivative, prime).integral()
    series = nmod_poly([1], prime)
    precision = 1
    while precision <= limit:
        precision = min(2*precision, limit+1)
        dlog = series.derivative().mul_low(series.inverse_series_trunc(precision-1), precision-1)
        series = series.mul_low(1+logarithm.truncate(precision)-dlog.integral(), precision)
    return sum(map(int, series)) % prime


def check_small():
    limit = 24
    shells = norm_shells(limit)
    direct = Counter()
    for a, b, c in product(range(-24, 25), range(-8, 9), range(-2, 3)):
        pos = sum(max(x, 0) for x in (a, 3*b, 9*c))
        direct[max(pos, pos-a-3*b-9*c)] += 1
    assert shells == [direct[i] for i in range(limit+1)]
    # Independently recover the heights from the pole and zero orders
    # on E itself, including the layer at the identity.
    for v in product(range(-3, 4), repeat=4):
        e = []
        for value in reversed(v):
            e.insert(0, value+2*sum(e))
        pole = 2*max(0, sum(e))
        for j in range(4):
            val = e[j]-2*sum(e[j+1:])
            assert val == v[j]
            pole += 2*3**j*max(0, -val)
        assert pole == 2*max(sum(3**j*max(0, sign*x) for j, x in enumerate(v))
                             for sign in (1, -1))
    for dist, counts in zip((shells, [1]+[6*j for j in range(1, limit+1)]), costs(limit)):
        terms = [1]+[0]*limit
        for cost, copies in counts.items():
            for _ in range(copies):
                for i in range(limit, 0, -1):
                    terms[i] += sum(terms[i-cost*j]*dist[j] for j in range(1, i//cost+1))
        assert sum(terms) % 65537 == count_mod(dist, counts, 65537)


def finite():
    n = 2**18+2
    assert n == 2*3*43691 and fmpz(43691).is_prime() and fmpz(n+1).is_prime()
    assert all(pow(2, n//p, n+1) != 1 for p in (2, 3, 43691))
    index = gcd(n, pow(2, n, n)-1)
    assert index == 3
    limit = (n-1)//4
    prime = 2**30
    values = []
    for dist, counts in zip((norm_shells(limit), [1]+[6*j for j in range(1, limit+1)]), costs(limit)):
        value, modulus = 0, 1
        for _ in range(45):
            prime += 1
            while not fmpz(prime).is_prime():
                prime += 1
            residue = count_mod(dist, counts, prime)
            value += modulus*((residue-value)*pow(modulus, -1, prime) % prime)
            modulus *= prime
        values.append(value)

    norm, relative = values
    norm = (norm+index-1)//index
    bounds = (867, 1237, 2104)
    assert all(x > 2**b for x, b in zip((norm, relative, norm*relative), bounds))
    print("Degree 262146 lower binary logarithms:", bounds)


def constants():
    density = arb.pi()/(6*arb(3).sqrt())
    for p in range(5, 1001):
        if not fmpz(p).is_prime():
            continue
        q, count = (p, 2) if p % 3 == 1 else (p*p, 1)
        if q <= 1000:
            density *= (1+1/arb(q*(q-1)))**count
    # Midpoint sums for a convex log partition function.
    shells = norm_shells(2048)
    integral = arb(0)
    for i in range(-20, 5):
        step = arb(2)**i/128
        for j in range(128):
            x = (128+j+arb(1)/2)*step
            t = (-x).exp()
            f = arb(0)
            for v in reversed(shells):
                f = f*t+v
            integral += step*f.log()
    norm = (density*integral).sqrt()/arb(2).log()
    relative = (density*3/2*(arb.pi()**2+arb(2).acosh()**2)/2).sqrt()/arb(2).log()
    assert norm > arb(17054)/10000 and relative > arb(24303)/10000
    assert norm+relative > arb(41357)/10000
    print("Asymptotic lower constants:", norm, relative, norm+relative)


def sector(lim, relative):
    def sector_all(x):
        if relative:
            return x*(x+1)//2, (5*(x*(x+1)//2)**2+x*(x+1)//2)//6
        n, m = unrestricted_pairs(x)
        return n+x-x//3, m+sum_squares(x)-9*sum_squares(x//3)
    cnt, total = sector_all(lim)
    even, sub = sector_all(lim//2)
    return cnt-even, total-4*sub


def bins(relative, temperature):
    limit = 2**82
    max_height, precision, denominator = 256, 65536, 32
    coeff = [1]+[6*j for j in range(1, max_height+1)] if relative else norm_shells(max_height)
    previous_count = previous_sum = 0
    mean = Fraction()
    bits = arb(0)
    for i in range(1, 4*denominator+1):
        count_to, sum_to = sector(i*2**21//denominator, relative)
        count, norm_sum = count_to-previous_count, sum_to-previous_sum
        previous_count, previous_sum = count_to, sum_to
        exponent = -arb(temperature)*i*i/(100*denominator**2)
        base = int((precision*exponent.exp()+arb(1)/2).floor().unique_fmpz())
        weights = [c*base**j*precision**(max_height-j) for j, c in enumerate(coeff)]
        mass = sum(weights)
        visits = [count*w//mass for w in weights]
        visits[0] += count-sum(visits)
        mean += Fraction(norm_sum*sum(j*v for j, v in enumerate(visits)), count)
        bits += (arb(count+1).lgamma()-sum(arb(v+1).lgamma() for v in visits if v)
                 +sum(v*arb(c).log() for c, v in zip(coeff, visits) if v and c != 1))/arb(2).log()
    kept = 1-mean/(limit+1)
    assert kept > Fraction(1, 250)
    return bits+(arb(kept.numerator)/kept.denominator).log()/arb(2).log()


def large():
    index = check_integer_order(2**84+2)
    assert index == 3
    for relative in (False, True):
        for lim in range(1, 50):
            norms = [a*a-a*b+b*b for a in range(1, lim+1) for b in range(a)
                     if (a % 2 or b % 2) and (relative or (a+b) % 3)]
            assert sector(lim, relative) == (len(norms), sum(norms))
    norm = bins(False, 179)-arb(index).log()/arb(2).log()
    relative = bins(True, 259)
    bounds = (7101695399212, 10206666927631, 17308362326843)
    assert all(x > b for x, b in zip((norm, relative, norm+relative), bounds))
    print("Degree 2^84+2 lower binary logarithms:", bounds)


if __name__ == '__main__':
    ctx.prec = 128
    check_small()
    constants()
    large()
    finite()
