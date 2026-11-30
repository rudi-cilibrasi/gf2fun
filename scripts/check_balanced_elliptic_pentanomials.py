"""Verify elliptic factorizations of the two dyadically aligned balanced pentanomials.

Requires python-flint 0.9.0 and SymPy. With --profile H, compute the exact
two branch profiles in both families from integer factorizations alone.
The default also factors the actual binary polynomials through H=8.
"""
import argparse
from collections import Counter
from math import gcd, prod
import json
from flint import fmpz

from sympy import divisors, n_order, totient

from check_factor_base import DATA
from check_three_point_sparse_pullbacks import R, X, require


def branch(h, backward, sign):
    # In Z[p]/(p²+2), represent lambda=A+Bp.
    t = (-2)**(h//2)
    a, b = (0, t) if h % 2 else (t, 0)
    if backward:
        a, b = a-2*b-sign, a+b
    else:
        a, b = a-sign, b-sign
    M = a*a+2*b*b
    require(gcd(a,b) == gcd(M,b) == 1 and M % 2 == 1, "nonprimitive kernel")
    c = -a*pow(b, -1, M) % M
    require((c*c+2) % M == 0 and gcd(c,M) == 1, "bad Frobenius scalar")
    return M, c


def orbit_degree(c, e):
    if e == 1:
        return 1
    d = int(n_order(c % e,e))
    return d//2 if d % 2 == 0 and pow(c,d//2,e) == e-1 else d


def profiles(h, backward):
    out = []
    for sign in (1,-1):
        M,c = branch(h,backward,sign)
        factors, norm_one = Counter(), Counter()
        for raw in divisors(M):
            e = int(raw)
            if e == 1 or (sign == -1 and e == 3):
                continue
            d = orbit_degree(c,e)
            count, rem = divmod(int(totient(e)), 2*d)
            require(rem == 0, "nonintegral orbit count")
            factors[d] += count
            if e % 3 == 0 and d == 3*orbit_degree(c,e//3):
                norm_one[d] += count
        require(sum(k*v for k,v in factors.items()) == (M-1)//2-int(sign == -1),
                "incomplete branch")
        out.append((factors,norm_one))
    return out


def polynomial(h, backward):
    q = 1 << h
    a, b = q-1, q if backward else 1
    f = (1+X**a)*(1+X**b)**2 + X**b
    # Observe the reciprocal root in the backward elliptic equation.
    return R(list(reversed(list(f)))) if backward else f


def direct(h, backward):
    f = polynomial(h,backward)
    require(f.gcd(f.derivative()).is_one(), "repeated factor")
    t = X.pow_mod(1 << h,f) if backward else X
    add = X**3
    trace = R.zero()
    for _ in range(h):
        trace += add
        add = add*add % f
    signed = []
    for (sign, (expected, norm_one)) in zip((1,-1),profiles(h,backward),strict=True):
        B = f.gcd((trace+int(sign == 1))*(1+t)**3+t**4)
        signed.append(B)
        factors = [(p,e) for p,e in B.factor()[1]] if B.degree() else []
        require(all(e == 1 for p,e in factors) and Counter(p.degree() for p,e in factors) == expected,
                f"incorrect signed profile at h={h}, backward={backward}, sign={sign}")
        actual = Counter()
        for p,_ in factors:
            d = p.degree()
            if d % 3:
                continue
            r = X % p
            image = (r+1+r.inverse_mod(p)**2) % p
            if image.pow_mod(1 << (d//3),p) == image:
                exponent = ((1 << d)-1)//((1 << (d//3))-1)
                require(r.pow_mod(exponent,p).is_one(), "relative norm is nontrivial")
                actual[d] += 1
        require(actual == norm_one, "norm-one strata differ")
    require(signed[0]*signed[1] == f, "signed factors do not reconstruct the pentanomial")
    return f


def three_tower():
    H = X
    s = X**3+X**2+1
    residue = 0
    for j in range(2,9):
        M = 3**j
        c, = [c for c in range(1,M,3) if (c*c+2) % M == 0]
        period = M//3
        require(int(n_order(c,M)) == period, "wrong rational three-primary order")
        old = period//3
        residue, = [i for i in range(residue,period,old) if pow(c,i,M) == (-1-c) % M]
        for backward in (False,True):
            for h in range(1,250):
                n,_ = branch(h,backward,-1)
                require((n % M == 0) == ((h+residue if backward else h-residue) % period == 0),
                        "incorrect three-adic progression")
        if j <= 5:
            d = H.degree()
            H = sum((X**(2*(d-i))*s**i for i in range(d+1) if H[i]),R.zero())
            require(H.is_irreducible() and H.degree() == period, "incorrect division polynomial")
            for h in range(1,11):
                for backward in (False,True):
                    present = polynomial(h,backward) % H == 0
                    require(present == ((h+residue if backward else h-residue) % period == 0),
                            "division polynomial has the wrong actual occurrence")
            if j == 3:
                require(H == 1+X**3+X**4+X**7+X**9 and X.pow_mod(73,H).is_one(),
                        "wrong degree-nine imprimitive pentanomial")
    print("Verified rational 3-power torsion progressions through 3^8 and direct factors through 3^5.")


def large_example():
    primes = json.loads((DATA/"balanced-elliptic-factors-2176.json").read_text())
    t = 1 << 2176
    require(prod(primes) == t-1 and all(fmpz(p).is_prime() for p in set(primes)),
            "incomplete Lucas factors")
    M,c = branch(4353,False,1)
    require(M == 1+2*(t-1)**2 and (c*(t-1)) % M == 1, "incorrect large kernel")
    modulus = fmpz(M)
    divisors = {2,*primes}
    require(pow(fmpz(2),M-1,modulus) == 1 and all(
        gcd(pow(fmpz(2),(M-1)//p,modulus)-1,M) == 1 for p in divisors), "Lucas test failed")
    require(pow(fmpz(c),M-1,modulus) == 1 and all(
        pow(fmpz(c),(M-1)//p,modulus) != 1 for p in divisors), "wrong Frobenius order")
    d = (t-1)**2
    L, B = 147*(1 << 1081), (1 << 2174)+1
    # S >= 7L²/36 - (8/3)L(1+log L) - 8L, and log L < bit_length(L).
    require(L % 6 == 0 and 7*L*L-96*L*(1+L.bit_length())-288*L >= 36*B
            and 3*L*L*B < d, "insufficient multiplicatively independent functions")
    print("At h=4353 the positive kernel yields one degree-(2^2176-1)^2 factor; "
          "every root has multiplicative order greater than 2^(2^2174).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=int, metavar="H")
    args = parser.parse_args()
    if args.profile is not None:
        if args.profile < 1:
            parser.error("H must be positive")
        for backward in (False,True):
            for sign, (profile, norm) in zip((1,-1),profiles(args.profile,backward),strict=True):
                M,_ = branch(args.profile,backward,sign)
                print(f"{'backward' if backward else 'forward'} {sign:+d} M={M} "
                      f"degrees={sorted(profile.items())} norm-one={sorted(norm.items())}")
        return
    primitive = []
    for h in range(1,9):
        for backward in (False,True):
            f = direct(h,backward)
            if f.is_irreducible():
                n = f.degree()
                primes = {3:(7,),5:(31,),9:(7,73)}[n]
                require(all(not X.pow_mod(((1 << n)-1)//p,f).is_one() for p in primes),
                        "unexpected imprimitive small case")
                primitive.append((h,backward,n))
    require(primitive == [(1,False,3),(1,True,5),(2,False,5),(3,False,9)],
            "incorrect irreducible exceptions")
    print("16 literal polynomials: both signed factors and every constituent degree passed; "
          "four whole-polynomial primitive cases, one of weight three.")
    three_tower()
    large_example()


if __name__ == "__main__":
    main()
