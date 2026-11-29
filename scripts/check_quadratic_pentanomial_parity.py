"""Verify both discriminant formulas, split counts and the degree-4021 order.

Requires python-flint. Use --gp /path/to/gp for the archived integer prime
certificate, or --field-only to omit the integer primality checks.
"""
import argparse
import json
from math import gcd,prod
from pathlib import Path

from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly

from check_product_range import certified_primes, prime_index_powers


DATA = Path(__file__).resolve().parents[1]/"data"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def support(n,k,d,v,alternate):
    require(n%2 == d%2 == 1 and k >= 32 and k.bit_count() == 1 and k <= 16*d <= 2*k and
            13*n <= 10*k*v <= 14*n and v >= 55 and gcd(n,v) == 1, "invalid parameters")
    D = d*v
    A = 2*n-(k+2*d)*v
    if alternate:
        require(32*d <= 3*k and v%2 == 1 and d > 1, "invalid alternate branch")
        taps = [2*D,A,n-D]
    else:
        taps = [A,2*n-k*v,n-D]
    require(0 < taps[0] < taps[1] < taps[2] < n,"colliding exponents")
    return taps


def verify_samples(n,k,d,discriminant):
    even = nmod_poly([0,1],2)
    integer = fmpz_poly([0,1])
    checks = 0
    for alternate in (False,True):
        residues = (1,3) if alternate else (0,1)
        modulus = 4 if alternate else 2
        for residue in residues:
            v = next(v for v in range((13*n+10*k-1)//(10*k),7*n//(5*k)+1)
                     if v%modulus == residue and gcd(n,v) == 1)
            taps = support(n,k,d,v,alternate)
            f = 1+sum((even**e for e in [*taps,n]),even*0)
            factors = f.factor()[1]
            parity = ((-1)**((n-1)//2)*n) % 8
            if alternate and (n-d*v)%4 == 2:
                parity = (parity+4)%8
            require(all(m == 1 for _,m in factors) and len(factors)%2 == int(parity == 1),
                    f"incorrect squarefreeness or factor parity at {(n,k,d,v,alternate)}")
            if discriminant:
                lift = 1+sum((integer**e for e in [*taps,n]),integer*0)
                delta = int(lift.discriminant())%8
                require(delta == parity, f"incorrect integer discriminant at {(n,k,d,v,alternate)}")
            checks += 1
    return checks


def check_witness(args):
    ring = fmpz_mod_poly_ctx(2)
    x = ring.gen()
    factors = {}
    for n,k,d,v in [(5243,64,5,109),(6341,64,5,131),(4021,32,3,173)]:
        taps = support(n,k,d,v,True)
        f = 1+x**n+sum((x**j for j in taps),ring.zero())
        require(f.is_irreducible(), f"reducible degree-{n} witness")
        factors[n] = f
        print(f"Irreducible in degree {n:,} with taps {taps}.")
    n = 4021
    f = factors[n]
    order = (1<<n)-1
    primes = list(map(int,json.loads((DATA/"mersenne-prime-degrees-3467-5087.json").read_text())[str(n)]))
    require(prod(primes) == order and len(set(primes)) == len(primes) == 6, "invalid degree-4021 factors")
    if not args.field_only:
        certified = certified_primes(DATA/"mersenne-prime-degrees-ecpp.json.gz",set(primes),args.gp)
        require(max(primes) in certified and all(fmpz(p).is_prime() for p in set(primes)-certified),
                "incorrect degree-4021 primality proof")
    taps = support(n,32,3,173,True)
    f = 1+x**n+sum((x**j for j in taps),ring.zero())
    require(x.pow_mod(order,f) == 1 and all(z != 1 for _,z in prime_index_powers(x,order,primes,f)),
            "degree-4021 order test failed")
    print("Verified the full group power and each of its six distinct prime-index powers.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp",default="gp")
    parser.add_argument("--field-only",action="store_true")
    args = parser.parse_args()
    direct = sum(verify_samples(n,32,3,True) for n in (1417,1419,1421,1423))
    factored = sum(verify_samples(n,64,5,False) for n in (5001,5003,5005,5007))
    print(f"Verified {direct} exact integer discriminants and {direct+factored} binary factor counts.")
    check_witness(args)


if __name__ == "__main__":
    main()
