"""Check the degree-1229 quintic curves and their boundary classes.

Use --points with an executable built from check_1229_grid_genus.cpp.
"""
import argparse
from math import gcd
from pathlib import Path

from flint import fmpz_poly, nmod_mat, nmod_poly

from check_1229_grid_genus import counts_at
from check_1229_grid24 import RING, X, Y, require
from check_1229_frobenius_curves import smooth_torus_points
from check_degree_1229 import GROUP, KNOWN, PRIMES, check_known_order
from check_factor_base import irreducible, modulus, polynomial
from period_coordinate import mask_of


def distinct(f, expected):
    """Exclude roots of unity among distinct eigenvalue ratios, modulo one prime."""
    prime = 1000000007
    a = nmod_poly(list(map(int, f)), prime)
    x = nmod_poly([0, 1], prime)
    d = a.degree()
    bound = d*(d-1)
    phi = list(range(2*bound*bound+1))
    for p in range(2, len(phi)):
        if phi[p] == p:
            for i in range(p, len(phi), p):
                phi[i] -= phi[i]//p
    count = 0
    for n in range(1, len(phi)):
        if phi[n] > bound:
            continue
        count += 1
        y = x.pow_mod(n, a)
        c = nmod_poly([1], prime)
        rows = []
        for _ in range(d):
            rows.append(c.coeffs()+[0]*(d-1-c.degree()))
            c = (c*y) % a
        require(nmod_mat(rows, prime).det() != 0, "power collision")
    require(count == expected, "totient census")


def jacobian(backend, genus, boundary, curve, taps, size):
    require(sorted(i+102*j for j, v in enumerate(curve)
                   for i in range(6) if v >> i & 1) == [0, *taps, 1229], "wrong model")
    f = modulus(1229, taps)
    require(irreducible(f), "reducible input")
    check_known_order(f)
    counts = [n+boundary for n in counts_at(backend, 1, [curve], genus)[0]]
    # Independently count using the quintic fibres in the opposite direction.
    swapped = [sum(((v >> i) & 1) << j for j, v in enumerate(curve)) for i in range(6)]
    for m, n in enumerate(counts, 1):
        require(smooth_torus_points(swapped, m)+boundary == n, "fibre count mismatch")
    a = [1]
    for i in range(1, genus+1):
        value = sum(a[i-j]*(counts[j-1]-1-2**j) for j in range(1, i+1))
        require(value % i == 0, "nonintegral Newton coefficient")
        a.append(value//i)
    a += [a[genus-i] << i for i in range(1, genus+1)]
    weil = fmpz_poly(a[::-1])
    print(taps, counts, "Jacobian order", weil(1))
    require(weil(1) == size and gcd(size, GROUP) == 1, "base order")
    extension = int(weil.resultant(fmpz_poly([0, 1])**1229-1))
    require(gcd(extension, GROUP) == 1, "extension order")
    if genus == 10:
        require(weil.derivative()(1) == 21269, "2-primary test")
        weil, rem = divmod(weil, fmpz_poly([2, 0, 1]))
        require(rem == 0, "elliptic factor")
    require(weil.factor()[1] == [(weil, 1)], "unexpected factorization")
    distinct(weil, 590 if genus == 10 else 1702)
    return f


def at_c(t, d):
    """Solve for Z at C with uniformizer t = 1/X."""
    z = polynomial(1)
    m = 1
    while m < d:
        m = min(m*2, d)
        value = (t**5+t**3*z+t**2*z**6+z**11+z**12).truncate(m)
        z += (value*(t**3+z**10).inverse_series_trunc(m)).truncate(m)
    require((t**5+t**3*z+t**2*z**6+z**11+z**12).truncate(d) == 0, "C expansion")
    return z


def functions(d):
    """Return a basis for L(dD-dC) as lists of Laurent monomials X^(-k) Z^j."""
    t = polynomial(2)
    u = 1+t**9+t**17+t**19
    require((1+u+t**9*u**6+t**17*u**11+t**19*u**12).truncate(22) == 0,
            "A expansion")
    z = at_c(t, d)
    powers = [1]
    p = polynomial(1)
    for _ in range(d//5+13):
        p = (p*z).truncate(d)
        powers.append(mask_of(p))
    basis, cols, solutions = {}, [], []
    mask = (1 << d)-1
    for k in range(5):
        for j in range(-(10*k//3), (d-12*k)//5+1):
            a = k+2*j
            pole = mask_of((u**(j+13)).truncate(-a)) << (22+a) if a < 0 else 0
            v = (((powers[j+13] << k) & mask) << 22) | pole
            w = 1 << len(cols)
            cols.append((k, j))
            while v:
                i = v.bit_length()
                if i not in basis:
                    basis[i] = v, w
                    break
                x, y = basis[i]
                v ^= x
                w ^= y
            else:
                solutions.append([pair for i, pair in enumerate(cols) if w >> i & 1])
    require(len(cols) == d+11, "incorrect column count")
    return solutions


def unit(f):
    for prime in (2, 3, 5, 23):
        require(not functions(2760//prime), "smaller boundary order")
    terms, = functions(2760)
    require(len(terms) == 1313, "wrong unit")
    h = 1+X**2*Y+X**3*Y**6+X**5*Y**11+X**5*Y**12
    g = RING.from_dict({(4-k, 13+j): 1 for k, j in terms})
    require(g.degrees() == (4, 565) and h.resultant(g, 0) == Y**65*(1+Y)**2760
            and h.resultant(g, 1) == X**48, "boundary norms")
    x = polynomial(2)
    # Multiply by X^4 Z^13 to remove negative powers, then undo at Z = X^102.
    a = sum(1 << (102*(j+13)-k+4) for k, j in terms)
    u = (polynomial(a)*x.pow_mod(GROUP-1330, f)) % f
    require(u != 0 and u.pow_mod(KNOWN, f) != 1, "missing cofactor component")
    for prime in PRIMES:
        y = u.pow_mod(GROUP//prime, f)
        require(y != 1, "known order test")
        if prime in PRIMES[:2]:
            e = {36871: 24190, 46703: 44435}[prime]
            require(y == x.pow_mod(e*(GROUP//prime), f), "wrong projected logarithm")
    for shift in (230, 2760+102*6624):
        v = (u*x.pow_mod(shift, f)) % f
        require(v.pow_mod(KNOWN, f) != 1 and
                all(v.pow_mod(GROUP//p, f) != 1 for p in PRIMES), "norm-one tests")
    print("Boundary order 2760, unit at the sparse point", hex(mask_of(u)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=Path, required=True)
    args = parser.parse_args()
    first = jacobian(args.points, 10, 4, [1, 4, 0, 0, 0, 0, 8, 0, 0, 0, 0, 32, 32],
                     (104, 615, 1127), 5520)
    jacobian(args.points, 15, 3, [1, 8, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 32],
             (105, 410, 411), 34782)
    require(gcd(1124*105*1229, GROUP) == 1 and 34782 == 31*1122, "ray factors")
    unit(first)


if __name__ == "__main__":
    main()
