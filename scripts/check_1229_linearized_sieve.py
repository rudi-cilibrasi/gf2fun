"""Exact finite differences, field error and parity tails for primitive spaces."""
import json
from fractions import Fraction as F
from math import comb, isqrt, prod

from flint import fmpz, nmod_poly

from check_1229_floor_69 import DATA, FLOOR, audit
from check_degree_1229 import PRIMES, COFACTOR

N = 1229
G = (1 << N)-1
PAIRS = {15: [], 16: [3], 17: [3, 5, 9], 18: [3, 5, 8, 11, 15, 20],
         19: [3, 5, 8, 11, 13, 16, 20, 23, 27, 32, 37, 43]}
# d, maximum weight, divisor sieve level and integer Krawtchouk coefficients.
# The vectors were rounded from eigenvectors for the tail and field error.
# Only the integer inequalities below are needed to validate them.
SCORES = {
    15: (488, 329, 10, [
        -116114586135045861277696,
        -30681802055307025711104,
        -7860093601651842088960,
        -1951555126814270816256,
        -469051359854740504576,
        -108884953472756449280,
        -24331214642795089920,
        -5210329565246176256,
        -1063219106563388544,
        -205304641134486336,
        -37185891822322000,
        -6245902182488859,
        -957650466021459,
        -130912962093899,
        -15330975938599,
        -1409803218725,
        -67905737463]),
    16: (479, 349, 10, [
        -2720537983668280889442304,
        -576614370621225198157824,
        -117157322693070028800000,
        -22731039380709155274752,
        -4187844224056749457408,
        -727144085907396755456,
        -117837729132706545664,
        -17597637768149178368,
        -2379969896526293504,
        -284107065703577248,
        -28684732270620984,
        -2242413723390312,
        -95914371735717]),
    17: (428, 393, 12, [
        -14414388980565723156840448,
        -2717878666017958642319360,
        -483656326535655488225280,
        -80578279439271804796928,
        -12437605051923364315136,
        -1753401523462837895168,
        -221244470590478974976,
        -24248215357431468032,
        -2197854770921556992,
        -149538575757521472,
        -5576080500094359]),
    18: (332, 463, 16, [
        16083219147959166887264256,
        3412726010376990991843328,
        681543587111555066494976,
        126973938565213197434880,
        21819404684783339438080,
        3406732058043708604416,
        473271972436060405760,
        56714495335650721792,
        5574273937144877056,
        408706261458161856,
        17569943477899862]),
    19: (173, 601, 20, [
        528268808882059248419209216,
        61882447089700444995321856,
        5657926044720554659807232,
        359398850654020323770368,
        11917033494369731084288]),
}


def triangular_example(k):
    """Check the divisibility pattern on a small actual factorization."""
    factors = {}
    for h in range(1, 1 << k, 2):
        v = nmod_poly([(h >> j) & 1 for j in range(k)], 2)
        a = [0]*((1 << (k-1))+1)
        for j in range(k):
            a[1 << j] = (h >> j) & 1
        fac = nmod_poly(a, 2).factor()[1]
        assert all(e == 1 for f, e in fac)
        factors[h] = (v, {str(f) for f, e in fac})
    used = set()
    for h, (v, labels) in factors.items():
        pivot = next(iter(labels-used))
        for w, other in factors.values():
            assert (pivot in other) == ((w % v).is_zero())
        used.update(labels)
    print(f'Checked {len(factors)} linearized polynomials in the triangular example.')


def model(k):
    m = 1 << (k-1)
    roots = [1]+[r for j in PAIRS[k] for r in (j, j+1)]
    assert roots == sorted(set(roots))
    a, b = PRIMES[:2]
    row = [prod(r-x for r in roots) for x in range(len(roots)+1)]
    scale = row[0]
    mean, cost = F(0), F(0)
    for j in range(len(roots)+1):
        coefficient = F(row[0], scale)
        moment = sum(F(comb(m, i)*comb(m, j-i), a**i*b**(j-i)) for i in range(j+1))
        mean += coefficient*moment
        cost += abs(coefficient)*comb(2*m, j)
        row = [v-u for u, v in zip(row, row[1:])]
    return len(roots), mean, cost


def independent_mean(k, degree):
    """Cross-check finite differences using ordinary moments via cumulants."""
    # From the derivative of log(1+(exp(t)-1)/p) for one Bernoulli trial.
    cumulants = [F(0)]*(degree+1)
    for p in PRIMES[:2]:
        v = [F(0)]
        for j in range(1, degree+1):
            v.append((F(1)-sum(comb(j-1, i-1)*v[i] for i in range(1, j)))/p)
            cumulants[j] += (1 << (k-1))*v[j]
    moments = [F(1)]
    for j in range(1, degree+1):
        moments.append(sum(comb(j-1, i-1)*cumulants[i]*moments[j-i]
                           for i in range(1, j+1)))
    coeffs = [F(1)]
    for h in [1]+[r for a in PAIRS[k] for r in (a, a+1)]:
        coeffs = [u-v/h for u, v in zip(coeffs+[F(0)], [F(0)]+coeffs)]
    return sum(a*b for a, b in zip(coeffs, moments, strict=True))


def score(i, d, coeffs):
    # (j+1) K_{j+1} = (d-2i) K_j - (d-j+1) K_{j-1}.
    prev, term, total = 0, 1, 0
    for j, c in enumerate(coeffs):
        total += term*c
        value, rem = divmod((d-2*i)*term-(d-j+1)*prev, j+1)
        assert not rem
        prev, term = term, value
    direct = sum(c*sum((-1)**t*comb(i, t)*comb(d-i, j-t) for t in range(j+1))
                 for j, c in enumerate(coeffs))
    assert direct == total
    return total*total


def check(k):
    m = 1 << (k-1)
    degree, mean, cost = model(k)
    targets = {15: '0.20482', 16: '0.12829', 17: '0.02949',
               18: '0.000957', 19: '0.000001003'}
    assert mean == independent_mean(k, degree) > F(targets[k])
    assert sum(2**(h.bit_length()-1) for h in range(1, 2*m, 2))*3 == 2*m*m+1
    d, bound, z, coeffs = SCORES[k]
    u = N-1-2*d
    assert 0 < d < N//2 and bound % 2 and len(coeffs) <= d+1
    average = sum(comb(d, j)*c*c for j, c in enumerate(coeffs))
    mass = sum(comb(d, j)*abs(c) for j, c in enumerate(coeffs))**2
    assert sum(comb(d, i)*score(i, d, coeffs) for i in range(d+1)) == average << d
    # At most 15 other prime divisors including the two known large ones.
    other = m*(sum(F(1, p) for p in PRIMES[2:])+F(13, FLOOR))
    err = (F((1 << d)*(isqrt(G)+1)*(2*d+degree*(2*m+1)//3+3)*mass, G*average)
           * (cost+15*m))
    # Odd total weight >= bound+2, so i+y >= bound and i+y is odd.
    heavy = 0
    for i in range(d+1):
        ways = sum(comb(u, y) for y in range(max(0, bound-i), u+1) if (i+y) % 2)
        heavy += comb(d, i)*score(i, d, coeffs)*ways
    tail = F(N*heavy*(1 << d), G*average)
    level = F(z+3, 4)
    t = u//(2*z+1)
    assert t > 0
    leakage = F(N*(1 << (N-1)), G*isqrt(comb(u, t)))*(F(2**(z-1))/level)**2
    tail = tail/level+leakage
    lower = (mean-other-err-tail)*G*average/((1 << d)*N*mass)
    assert lower > 0
    bits = (lower.numerator//lower.denominator).bit_length()-1
    assert lower > 2**bits
    assert bits >= {15: 631, 16: 658, 17: 721, 18: 819, 19: 1001}[k]
    print(k, d, bound, degree, f'{float(mean):.8g}', f'{float(err):.8g}',
          f'{float(tail):.8g}', bits)


if __name__ == '__main__':
    assert PRIMES[:2] == (36871, 46703) and prod(PRIMES)*COFACTOR == G
    triangular_example(8)
    assert all(fmpz(p).is_prime() for p in PRIMES)
    audit(json.loads(DATA.read_text()))
    assert FLOOR**14 > COFACTOR
    assert all(pow(2, j, N) != 1 for j in range(1, N-1))
    for dim in SCORES:
        check(dim)
