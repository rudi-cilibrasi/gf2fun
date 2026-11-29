"""Verify the effective all-degrees prescribed-norm projective-orbit theorem.

Uses only Python's standard library. Small fields are constructed by a proved
primitive binary modulus; the larger-degree bounds use integer arithmetic.
"""

from functools import cache
from itertools import combinations
from fractions import Fraction
from math import gcd, prod


def require(value, message):
    if not value:
        raise ArithmeticError(message)


@cache
def primes_of(n):
    primes = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    return tuple(primes + ([n] if n > 1 else []))


def mul(x, y, modulus):
    n = modulus.bit_length()-1
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x >> n:
            x ^= modulus
        y >>= 1
    return result


def power(x, e, modulus):
    value = 1
    while e:
        if e & 1:
            value = mul(value,x,modulus)
        x = mul(x,x,modulus)
        e >>= 1
    return value


def field_tables(n):
    q = 1 << n
    g = q-1
    for modulus in range(q+1,2*q,2):
        if power(2,g,modulus) == 1 and all(power(2,g//p,modulus) != 1 for p in primes_of(g)):
            break
    else:
        raise ArithmeticError('missing binary primitive modulus')
    exp = [1]*g
    log = [-1]*q
    for k in range(1,g):
        y = exp[k-1] << 1
        exp[k] = y^modulus if y >= q else y
    for k, x in enumerate(exp):
        log[x] = k
    require(log[0] == -1 and min(log[1:]) == 0,'incorrect multiplicative generator')
    return modulus,exp,log


def small_field(n):
    q = 1 << n
    g,circle = q-1,q+1
    modulus,exp,log = field_tables(n)
    def product(x, y):
        return exp[(log[x]+log[y]) % g] if x and y else 0
    def dickson(t,k):
        a,b = 0,t
        for bit in bin(k)[2:]:
            c = product(a,b)^t
            if bit == '1':
                a,b = c,product(b,b)
            else:
                a,b = product(a,a),c
        return a
    for tau in range(1,q):
        if dickson(tau,circle) == 0 and all(dickson(tau,circle//p) != 0 for p in primes_of(circle)):
            break
    else:
        raise ArithmeticError('missing full-order circle trace')
    full_trace = bytearray(g)
    a,b = 0,tau
    for k in range(1,1+circle//2):
        if gcd(k,circle) == 1:
            require(b and not full_trace[log[b]],'repeated primitive circle trace')
            full_trace[log[b]] = 1
        a,b = b,product(b,tau)^a
    require(2*sum(full_trace) == prod((p-1) for p in primes_of(circle))
            * (circle//prod(primes_of(circle))),'incomplete circle trace table')
    primitive = [gcd(i,g) == 1 for i in range(g)]
    choices = [i for i in range(g) if primitive[i]]
    failed = []
    for j in range(1,g):
        r1 = 1^exp[j]
        for i in choices:
            if not primitive[(j-i) % g]:
                continue
            t = r1^exp[i]
            if not t:
                continue
            h = 2*log[t]
            if full_trace[(h-j) % g] and full_trace[(h-i) % g] and full_trace[(h-i-j) % g]:
                break
        else:
            failed.append(exp[j])
    return modulus,failed


def directly_missed(n):
    """Enumerate every w in the degree-2n field independently at the exceptional degrees."""
    q = 1 << n
    order = q*q-1
    _, exp, log = field_tables(2*n)
    seen = set()
    for j in range(1,order):
        if gcd(j,q+1) != 1:
            continue
        t = log[exp[j]^1]
        if gcd(t,order) == gcd(j-t,order) == 1:
            seen.add(j % (q-1))
    return {i for i in range(1,q-1) if i not in seen}


SMALL = tuple(p for p in range(3,2048,2) if primes_of(p) == (p,))


def sieve_factors(value):
    primes = []
    for p in SMALL:
        if value % p == 0:
            primes.append(p)
            while value % p == 0:
                value //= p
    return primes,(value.bit_length()-1)//11


def bonferroni(q, np, cp, unseen_n, unseen_c):
    """Certify a positive lower bound without factoring either large residual."""
    # Each tuple is (prime, density deficit upper bound, nonconstant
    # Fourier mass upper bound, total mass to density ratio upper bound).
    norm = [(p,Fraction(2,p),Fraction(3,2),3) for p in np]
    def circle(p):
        d = Fraction((p-1)*(p-2),p*p)
        return p,1-d,5*d,6
    exact = norm+[circle(p) for p in cp]
    possible = [v for v in exact if v[0] <= 11]
    unknown = unseen_n*[(2048,Fraction(2,2048),Fraction(3,2),3)]
    unknown += unseen_c*[(2048,circle(2048)[1],5,6)]
    for k in range(len(possible)+1):
        for chosen in combinations(possible,k):
            tail = [v for v in exact if v not in chosen]+unknown
            delta = 1-sum(v[1] for v in tail)
            if delta <= 0:
                continue
            R = prod(v[3] for v in chosen)
            error = (R-1)*delta+R*sum(v[2] for v in tail)
            if ((q+1)*delta)**2 > 4*q*error**2:
                return True
    return False


def analytic():
    # For each odd small prime p the contribution to the global overhead is
    # at most 11-floor(log2(p)). Distinct prime sets for G and Q are disjoint.
    slack = sum(11-(p.bit_length()-1) for p in SMALL)
    require(slack == 694 and 6**5 < (1<<13) and 3**5 < (1<<8),'large-degree constants')
    # 55 n / 2 > 55 + 21 n + 13 + 13*slack for all n >= 1400.
    require(13*1400 > 2*(55+13+13*slack),'large-degree threshold')
    for n in range(19,1400):
        q = 1 << n
        np, nu = sieve_factors(q-1)
        cp, cu = sieve_factors(q+1)
        R = 3**(len(np)+nu)*6**(len(cp)+cu)
        if (q+1)**2 <= 4*q*(R-1)**2:
            require(bonferroni(q,np,cp,nu,cu),f'no positive analytic certificate at degree {n}')
    print('Analytic bounds establish the prescribed orbit for every n >= 19.')


def main():
    analytic()
    for n in range(2,19):
        modulus,bad = small_field(n)
        if n in (2,3):
            require(len(bad) == (1<<n)-2,'expected every prescribed norm to fail')
        elif n in (4,6):
            require(len(bad) == 2 and all(mul(x,x,modulus)^x == 1 for x in bad),
                    'exceptional norms differ from primitive cube roots')
        else:
            require(not bad,f'unexpected missing prescribed norm in degree {n}')
        if n <= 6:
            q = 1 << n
            missed = directly_missed(n)
            expected = (set(range(1,q-1)) if n <= 3 else
                        {(q-1)//3,2*((q-1)//3)} if n in (4,6) else set())
            require(missed == expected,'direct extension-field count disagrees')
        print(f'n={n:2}   modulus={modulus:#x}   missed={len(bad)}',flush=True)


if __name__ == '__main__':
    main()
