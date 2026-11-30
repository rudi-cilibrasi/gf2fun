"""Verify the quartic's boundary units and their exact specializations.

Pass --ntl PATH to replay the large binary field powers with the C++17 checker
of the same name. It requires NTL and GMP.
"""
import argparse
import json
from itertools import product
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from sympy import Matrix

from batch_degree_1229 import block_product
from check_1229_genus_three_functions import local_zero
from check_1229_genus_three_pencils import COLUMNS, DATA, evaluate, norm_polynomial, read_pencils, require
from check_1229_sparse_norm_lifts import relative_primes
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES

# The six places lie above X=0 and infinity. The third and sixth have degree two.
DEGREES = (1, 1, 2, 1, 1, 2)
FORMS = (
    (1, ("01", "0"), (1, 1, 1, 0, 0, 0)),
    (3, ("3361", "411", "17", "1"), (0, 5, 1, 3, 0, 1)),
    (4, ("21615", "7772", "715", "21"), (5, 6, 0, 1, 4, 0)),
    (5, ("700557", "63750", "4306", "471"), (0, 3, 2, 9, 4, 0)),
    (7, ("64325155", "1543660", "475360", "67161"), (0, 3, 0, 0, 23, 1)),
)
# The three rational functions from the seven earlier fibres, modulo constants.
POWERS = ((424,-200,161,-112,-18), (-155,305,31,-75,-34), (960,-105,-192,187,52))
CLASSES = (925,1202,526,0,1,194)
EQUATION = ("00001", "001626", "064544", "226345", "0001")
TAPS = ((1,2,627),(1,3,740),(1,8,295),(1,26,873),(1,30,857),(1,30,965))


def geometry():
    base = fmpz_mod_poly_ctx(2)
    field = fq_default_ctx(modulus=base([1,1,0,0,0,0,1]), var="t")
    elements = [field([i >> j & 1 for j in range(6)]) for i in range(64)]
    z = next(v for v in elements if (v**3+v+1).is_zero())
    constants = [(i&1)+((i>>1)&1)*z+((i>>2)&1)*z**2 for i in range(8)]
    eta = next(v for v in elements if (v*v+constants[4]*v+constants[6]).is_zero())
    require(eta not in constants, "quadratic place splits")
    ring = fq_default_poly_ctx(field)
    places = (("finite",2),("finite",5),("finite",8),("infinity",3),("infinity",4),("infinity",8))
    rows = []
    for degree, form, zeros in FORMS:
        require(len(form) == min(degree,3)+1 and
                all(len(s) <= degree+1-j for j,s in enumerate(form)), "bad section degree")
        require(sum(a*d for a,d in zip(zeros,DEGREES)) == 4*degree, "incomplete section divisor")
        for (chart,ordinate), order in zip(places,zeros):
            if order:
                local_zero(form,degree,chart,0,ordinate,order,ring,[*constants,eta])
        rows.append([a-(degree if i>=3 else 0) for i,a in enumerate(zeros)])
    matrix = Matrix(rows)
    require(abs(matrix[:,[0,1,2,4,5]].det()) == N and
            all(i%N == 0 for i in matrix*Matrix(CLASSES)), "incorrect unit lattice")
    require(Matrix(POWERS)*matrix == N*Matrix([[1,0,0,-1,0,0],[0,1,0,0,-1,0],
                                                [0,0,1,0,0,-1]]), "incorrect function powers")

    def decode(form):
        return [ring([constants[int(a)] for a in col]) for col in form]

    curve, cubic = decode(COLUMNS), decode(FORMS[1][1])
    x = ring.gen()
    require(norm_polynomial(ring,curve,cubic) == constants[5]*x**7 and
            constants[7]**4 == constants[5], "incorrect coordinate norm")
    # Check the entire quartic equation as a polynomial in U by five evaluations.
    for u in constants[:5]:
        section = [c*u for c in cubic]
        section[0] += constants[7]*x**2
        eq = sum((p*u**i for i,p in enumerate(decode(EQUATION))),ring.zero())
        require(norm_polynomial(ring,curve,section) == constants[5]*x**4*eq,
                "incorrect bivariate equation")

    # Enumerate every reduced zero/pole divisor of degree at most five on the six places.
    grouped = [[] for _ in range(6)]
    bounds = [range(1+5//d) for d in DEGREES]
    for v in product(*bounds):
        degree = sum(d*a for d,a in zip(DEGREES,v))
        if degree <= 5:
            grouped[degree].append(v)
    matches = []
    for group in grouped:
        for a,b in product(group, repeat=2):
            if any(i*j for i,j in zip(a,b)):
                continue
            v = tuple(i-j for i,j in zip(a,b))
            if v[0]+v[1]+2*v[2] == 1 and sum(i*j for i,j in zip(v,CLASSES))%N == 0:
                matches.append(v)
    require(matches == [(2,-3,1,-2,1,0)], "incorrect minimum among boundary units")
    print("Five units generate the full lattice of index 1229. The minimum boundary norm has degree five.")


def verify_seven_fibres():
    base = fmpz_mod_poly_ctx(2)
    k = fq_default_ctx(modulus=base([1,1,0,1]),var="z")
    ring = fq_default_poly_ctx(k)
    constants = [k([i>>j&1 for j in range(3)]) for i in range(8)]
    forms = [[ring([constants[int(s)] for s in col]) for col in raw] for _,raw,_ in FORMS]
    x = ring.gen()
    for row in read_pencils()["pencils"]:
        f = x**N+1+sum((x**i for i in row["taps"]),ring.zero())
        w = ring([constants[int(s)] for s in row["ordinate"]])
        values = []
        for form in forms:
            v = evaluate(form,w,f)
            conjugate = ring([c**2 for c in v])
            norm = v*conjugate*ring([c**2 for c in conjugate]) % f
            require(all(c==0 or c==1 for c in norm), "norm lies outside the sparse field")
            values.append(base([int(c==1) for c in norm]))
        modulus = base([int(i in (0,*row["taps"],N)) for i in range(N+1)])
        for powers, mask in zip(POWERS,row["norm_hex"],strict=True):
            value = prod((v.pow_mod(p,modulus) if p>=0 else v.inverse_mod(modulus).pow_mod(-p,modulus)
                          for v,p in zip(values,powers)),start=base.one()) % modulus
            require(sum(int(c)<<i for i,c in enumerate(value)) == int(mask,16), "wrong norm factor")
    print("Recovered the 21 original field elements from sections of degree at most seven.")


def field_checks(backend):
    q = GROUP+1
    rel = relative_primes()
    primes6 = (3,147481,15626381340863044838842129993)
    lower12 = (13,753917761,5282517249173664529,89371507939808928744006664501)
    upper12 = (103237,)
    require(all(fmpz(p).is_prime() for p in (*PRIMES,*primes6,*lower12,*upper12)),
            "incorrect known primes")
    step = 2**((N+1)//2)
    center = q*q+q+1
    pieces = ((q*q-q+1,primes6,6), (center-step*(q+1),lower12,12),
              (center+step*(q+1),upper12,12))
    composite = []
    floors = []
    for value, primes, d in pieces:
        residue, remainder = divmod(value,prod(primes))
        require(not remainder and gcd(residue,prod(primes)*d*N)==1
                and not fmpz(residue).is_probable_prime(), "incorrect residual component")
        require(gcd(block_product(residue,d*N,12),residue)==1, "new small residual divisor")
        composite.append(residue)
        floors.append(1+d*N*2**24)
    require(pieces[1][0]*pieces[2][0] == q**4-q*q+1, "incorrect twelfth cyclotomic split")
    probes = list(dict.fromkeys([*rel,*PRIMES,COFACTOR,*primes6,composite[0],13,103237,
                                *lower12[1:],*composite[1:]]))
    require(all(gcd(d,prod(probes[:i]))==1 for i,d in enumerate(probes)), "overlapping probes")
    rows = json.loads((DATA/"degree-1229-quartic-norm-units.json").read_text())["fibres"]
    require([tuple(v["taps"]) for v in rows]==list(TAPS), "incomplete fibre list")
    lines = [str(len(probes)),*map(str,probes)]
    for row in rows:
        lines.append(" ".join(map(str,[*row["taps"],row["polynomial_hex"]])))
    output = subprocess.run([backend],input="\n".join(lines)+"\n",text=True,check=True,
                            capture_output=True).stdout.splitlines()
    constant_orders = (585,585,195,585,117,39)
    for row, line, expected in zip(rows,output,constant_orders,strict=True):
        order,*failures = map(int,line.split())
        expect_fail = ({3} if order%9 else set()) | ({5} if order%5 else set())
        require(order==expected and failures == [int(d in expect_fail) for d in probes],
                "incorrect constant norm or field powers")
        print(tuple(row["taps"]), "constant norm order", order, "quartic relative index",prod(expect_fail))
    prime_floor = int(json.loads((DATA/"degree-1229-prime-pair-front.json").read_text())["floor"])
    bound = (KNOWN*prime_floor*(q+1)*(q*q+1)*prod(primes6)*prod(lower12)*prod(upper12)*prod(floors))
    require(bound.bit_length()-1==4474, "incorrect total order bound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ntl",type=Path,help="path to the compiled binary-field checker")
    args = parser.parse_args()
    geometry()
    verify_seven_fibres()
    if args.ntl:
        field_checks(args.ntl.resolve())
