"""Verify the common primitive first coordinate on three five-term curves.

Requires python-flint, NumPy and SymPy. The small-degree replay proves
existence directly in the few cases where the analytic lower bound is weak.
"""

from fractions import Fraction
from math import gcd, isqrt, prod

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx
from sympy import primerange

from check_1229_paired_rational_maps import GROUP, KNOWN, N, ONE, POINTS, PRIMES, X, require


def fibers(u, ring):
    d0, d1 = u**3+1, u**3+u+1
    if d0 == 0 or d1 == 0:
        return []
    targets = (u+1+1/u, u/d0, u/d1)
    if any(t.trace() != 0 for t in targets):
        return []
    z = ring.gen()
    result = []
    for j, t in enumerate(targets):
        vs = []
        for w, _ in (z**2+z+ring(t)).roots():
            if j == 0:
                vs.append(w)
            elif j == 1:
                vs.append(1/w)
            else:
                vs.append(w/(1+w))
        result.append(vs)
    return result


def witnesses(n, primes):
    field = fq_default_ctx(2, n, "g")
    ring = fq_default_poly_ctx(field)
    q = 1 << n
    def primitive(value):
        return value != 0 and all(value**((q-1)//p) != 1 for p in primes)

    for mask in range(1, min(q, 2048)):
        u = field([(mask >> k) & 1 for k in range(n)])
        if primitive(u):
            vs = fibers(u, ring)
            if vs and all(any(primitive(v) for v in pair) for pair in vs):
                return mask
    return None


def positive(q, theta, k):
    return q*theta**4 > 16**k*(70*(isqrt(q)+1)+21)


def all_degrees():
    primes = list(primerange(3, 65537))
    initial = primes[:163]
    theta = prod(Fraction(p-1, p) for p in initial)
    require(initial[-1] == 971 and (1 << 1340)*(theta*971/970)**8 > 72**2*256**162 and
            prod(initial)*theta**8 > 72**2*256**163 and 970**8 > 256*971**7,
            "primorial threshold failed")

    checked = []
    for n in range(1, 1340):
        q = 1 << n
        rem = q-1
        extracted = []
        for p in primes:
            if rem % p == 0:
                extracted.append(p)
                while rem % p == 0:
                    rem //= p
        known = prod((Fraction(p-1, p) for p in extracted), start=Fraction(1))
        h = (rem.bit_length()-1)//16
        if positive(q, known*Fraction(65536, 65537)**h, len(extracted)+h):
            continue
        require(n <= 180, "unexpected small-factor sieve exception")
        extra = [(int(p), e) for p, e in fmpz(rem).factor()]
        require(prod(p**e for p, e in extra) == rem and all(fmpz(p).is_prime() for p, _ in extra),
                "incomplete remaining factorization")
        full = extracted+[p for p, _ in extra]
        if positive(q, prod((Fraction(p-1, p) for p in full), start=Fraction(1)), len(full)):
            continue
        witness = witnesses(n, full)
        require((witness is not None) == (n >= 7), "wrong primitive-coordinate threshold")
        checked.append(n)
    require(checked[:6] == list(range(1, 7)) and checked[-1] == 180, "missing endpoint check")
    print("Finite fields requiring an explicit point or exhaustive test:", checked)


def sparse_fibers():
    marked = {(67, 134, 648): -581, (313, 626, 771): 313,
              (249, 573, 822): -573, (128, 495, 990): -495}
    for taps, exponent in marked.items():
        f = X**N+sum((X**k for k in taps), ONE)
        require(taps in POINTS and f.is_irreducible() and gcd(exponent, GROUP) == 1,
                "invalid sparse-coordinate example")
        field = fq_default_ctx(modulus=f, fq_type="FQ_NMOD")
        u = field.gen()**exponent
        pairs = fibers(u, fq_default_poly_ctx(field))
        require(len(pairs) == 3 and all(len(set(vs)) == 2 for vs in pairs), "missing common fiber")
        for x, y, z in zip(*pairs):
            require(x*x+x == u+1+1/u and y*y/(1+y) == u*u+1/u
                    and z+1/z == u*u+1/u+1, "wrong common fiber")
        values = [u, *(v for pair in pairs for v in pair)]
        tests = [all(v**(GROUP//p) != 1 for p in PRIMES) and v**KNOWN != 1 for v in values]
        require(all(tests), "small-order or prime-index failure")
        print(taps, exponent, "eight points, all seven coordinates passed the four prime-index tests")

    q = GROUP+1
    loss = sum((Fraction(1, p) for p in PRIMES), Fraction(13, 306915609028624514345))
    require(q*(1-4*loss) - 16**17*(70*(isqrt(q)+1)+21) > Fraction(999805, 1000000)*q,
            "degree-1229 common-generator lower bound failed")


if __name__ == "__main__":
    all_degrees()
    sparse_fibers()
