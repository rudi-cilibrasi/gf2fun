"""Check primitive pentanomials on the elliptic quintic and tripling graphs.

Run with python-flint, NumPy, SymPy and a compiled check_large_prime_degree_supports.cpp.
Use --aligned-only for the finite dyadic controls. Full certificates for the
large integer factors can be replayed separately with --prime-proofs and PARI/GP.
"""
import argparse
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from flint import fmpz

from check_balanced_elliptic_pentanomials import orbit_degree
from check_factor_base import DATA
from check_large_circle_orders import mersenne_prime
from check_three_point_sparse_pullbacks import R, X, require


# (field degree, isogeny degree, signed input exponent)
ROWS = (
    (44431, 5, -7656),
    (44431, 9, -4264),
    (84211, 5, 10737),
    (86243, 5, 10325),
    (86243, 9, -9367),
    (110503, 5, 476),
)


def graph(d):
    return 1+X**3+X**d, X**2+X**(d-1)


def support(n, d, u):
    # Evaluate U(X^u) + X^v D(X^u) as a Laurent polynomial, then normalize.
    v = n - ((d-1)*u if u > 0 else (d-2)*abs(u))
    raw = [0, 3*u, d*u, v+2*u, v+(d-1)*u]
    taps = sorted(j-min(raw) for j in raw)
    require(len(set(taps)) == 5 and taps[0] == 0 and taps[-1] == n,
            "specialization does not give a degree-n pentanomial")
    G = (1 << n)-1
    require(gcd(u*v, G) == 1 and (u-v) % G, "graph coordinates are not distinct unit powers")
    return taps[1:-1], v


def dyadic():
    controls = {}
    for d in (5, 9):
        U, D = graph(d)
        if d == 5:
            require(D == (X**2+X)**2 and U == X*D+1, "incorrect quintic chord formula")
        else:
            chord = X+X**4
            require(D == chord**2 and U == (1+X**3+X**6)**2+chord**3,
                    "incorrect tripling chord formula")
        require(U.gcd(D).is_one(), "common graph factor")
        for h in range(1, 8):
            q = 1 << h
            for reverse in (False, True):
                F = X*D**q+U**q if reverse else X**q*D+U
                require(F.degree() == (d*q if reverse else q+d-1)
                        and sum(int(c) for c in F) == 5, "wrong dyadic graph support")
                factors = F.factor()[1]
                require(all(e == 1 for _,e in factors), "dyadic graph has a repeated root")
                degrees = Counter(f.degree() for f,_ in factors)
                require((len(factors) == 1) == ((d,h,reverse) == (5,2,False)),
                        "unexpected irreducible dyadic graph")
                if d == 9:
                    if h % 2:
                        require(all(k % 2 == 0 for k in degrees.values()), "sign profiles differ")
                    else:
                        t = 1 << (h//2)
                        orders = (3*t-1,3*t+1) if reverse else (abs(t-3),t+3)
                        largest = max(2*orbit_degree(2,m) for m in orders if m>1)
                        require(max(degrees) == largest <= (3*t if reverse else t+2),
                                "incorrect largest tripling factor")
                if d == 5 and not reverse and h <= 3:
                    controls[h] = sorted(f.degree() for f,_ in factors)
                    if h == 2:
                        require(F == 1+X**3+X**5+X**6+X**8 and
                                all(not X.pow_mod(255//p, F).is_one() for p in (3,5,17)),
                                "degree-eight index test failed")
    require(controls == {1:[2,4], 2:[8], 3:[2,10]}, "incorrect small quintic factors")
    print("Four dyadic graph alignments checked through h=7; sole primitive degree 8.", flush=True)


def prime_factors(n, args, cache):
    G = (1 << n)-1
    if n in (86243, 110503):
        mersenne_prime(n)
        return [G]
    if n == 44431:
        from check_mers_project_orders import prove_with_certificate
        row = json.loads((DATA/"complementary-order-witnesses.json").read_text())[str(n)]
        factors = row["order_factors"]
        certificates = row["primo_certificates"]
        for j,p in enumerate(factors):
            if str(j) in certificates:
                if args.prime_proofs:
                    prove_with_certificate(p, certificates[str(j)], args.gp, cache)
            else:
                require(fmpz(p).is_prime(), "integer factor is composite")
    else:
        from check_primitive_low_tail_orbits import check_certificate
        row = json.loads((DATA/"sparse-prime-quotient-sets.json").read_text())[str(n)]
        factors = row["small_prime_factors"]
        require(all(fmpz(p).is_prime() for p in factors), "small integer factor is composite")
        p, remainder = divmod(G,prod(factors))
        require(not remainder and len(str(p)) == row["cofactor_decimal_digits"],
                "incorrect certified cofactor")
        if args.prime_proofs:
            check_certificate(p, row, cache, args.gp, "full")
        factors = factors + [p]
    require(prod(factors) == G and all(p>1 for p in factors), "incomplete factor product")
    return sorted(set(factors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, nargs="?", help="compiled check_large_prime_degree_supports.cpp")
    parser.add_argument("--aligned-only", action="store_true")
    parser.add_argument("--degree", type=int, choices=sorted({n for n,d,u in ROWS}))
    parser.add_argument("--prime-proofs", action="store_true", help="also replay published integer prime certificates")
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--cache", type=Path, help="cache for any external integer certificates")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    dyadic()
    if args.aligned_only:
        return
    if args.backend is None:
        parser.error("supply a compiled check_large_prime_degree_supports.cpp or use --aligned-only")
    with TemporaryDirectory() as tmp:
        cache = args.cache or Path(tmp)
        for n in sorted({n for n,d,u in ROWS}):
            if args.degree and args.degree != n:
                continue
            factors = prime_factors(n, args, cache)
            for _,d,u in (row for row in ROWS if row[0] == n):
                taps,v = support(n,d,u)
                words = " ".join(str(j) for j in [n,*taps])
                native = [str(args.backend.resolve())]
                if len(factors) == 1:
                    inputs, expected = words+"\n", ["1"]
                else:
                    native.append("--orders")
                    inputs = "".join(f"{words} {p}\n" for p in factors)
                    expected = ["1 1 1"]*len(factors)
                run = subprocess.run(native, input=inputs, text=True, capture_output=True, check=True)
                require(run.stdout.splitlines() == expected, "irreducibility or prime-index test failed")
                print(f"{n=} d={d} taps={taps}, f(r^{u})=r^{v}: all three values primitive; "
                      f"{len(factors)} distinct order primes.", flush=True)


if __name__ == "__main__":
    main()
