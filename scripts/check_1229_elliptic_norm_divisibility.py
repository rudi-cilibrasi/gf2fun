"""Check signed elliptic three-components for every sparse degree-1229 support.

The archive uses one byte per oriented support, in public CSV order with each
representative followed by its reciprocal. Bits 0--1 give the elliptic trace:
0 for the identity, 1 for (0,0), 2 for (0,1). Bit 2 selects the translated
x-coordinate r+1. Use the NTL backend for the full polynomial-norm replay.
"""
import argparse
from collections import Counter
import csv
import gzip
import hashlib
import io
import os
from pathlib import Path
import subprocess

from flint import fq_default_ctx, fq_default_poly_ctx
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

ARCHIVE = DATA / "degree-1229-elliptic-norm-components.bin.gz"
DIGEST = "794627e4f2a001db2a73c60388b2710c5b498f9b1c8c0c7c0b35193c73203a04"
N = 1229
NAMED = {(2,6,15):0, (27,50,77):0, (77,646,861):0, (166,249,332):1,
         (332,726,1089):0, (136,683,819):0}


def signed_trace(f, x, y):
    total = None
    for _ in range(f.degree()):
        if total is None:
            total = (x,y)
        else:
            a,b = total
            if a == x:
                if b != y:
                    total = None
                else:
                    total = ((x**4) % f, (y**4) % f + 1)
            else:
                slope = (y+b)*(x+a).xgcd(f)[1] % f
                new_x = (slope*slope+x+a) % f
                total = (new_x, (slope*(a+new_x)+b+1) % f)
        x, y = x*x % f, y*y % f
    if total is None:
        return 0
    a,b = total
    require(a == 0 and b in (polynomial(0),polynomial(1)), "incorrect rational trace point")
    return 1+int(b[0])


def small_degrees():
    # Exhaust the polynomial norm form without Euclidean reconstruction.
    # Test its equivalence to cubic fibre splitting for all odd-degree
    # irreducibles through eleven, including degree nine.
    count = 0
    x, cube = polynomial(2), polynomial(8)
    for n in (3,5,7,9,11):
        m = (n-1)//2
        norms = set()
        for i in range(1 << (m+1)):
            a = polynomial(i)
            for j in range(1 << (m-1), 1 << m):
                b = polynomial(j)
                norms.add(mask_of(a*a+a*b+cube*b*b))
        for bits in range(1+(1 << n), 1 << (n+1), 2):
            f = polynomial(bits)
            if not irreducible(f):
                continue
            u, v = polynomial(1), polynomial(0)
            tr, t = polynomial(0), cube % f
            for _ in range(n):
                v2 = v*v % f
                u, v = v2, (u*u+(x+1)*v2) % f
                tr += t
                t = t*t % f
            require((bits in norms) == (tr == 0 and u == 1 and v == 0),
                    f"norm and cubic fibre disagree for {bits:#x}")
            selected = x + int(tr == 1)
            rhs = (selected**3) % f
            y = rhs
            for _ in range((n-1)//2):
                y = (y**4) % f + rhs
            require((y*y+y) % f == rhs and signed_trace(f,selected,y) == tangent_character(f,selected,y),
                    f"incorrect signed tangent resultant for {bits:#x}")
            count += 1
    require(count == 268, "incomplete small-degree audit")


def tangent_character(f, x, y):
    # N_(F_(q^2)/F4)(x+y+omega) by a resultant over F4. Characteristic
    # two removes signs in the Euclidean resultant formula.
    constants = fq_default_ctx(2,2,"w")
    ring = fq_default_poly_ctx(constants)
    w = constants.gen()
    require(w*w+w+1 == 0, "incorrect fourth roots field")
    a = ring(list(map(int,f)))
    b = ring(list(map(int,x+y))) + ring([w])
    result = constants.one()
    while b.degree() > 0:
        remainder = a%b
        require(not remainder.is_zero(), "zero tangent resultant")
        result *= b.leading_coefficient()**(a.degree()-remainder.degree())
        a, b = b, remainder
    result *= b[0]**a.degree()
    return [constants.one(), w, w+1].index(result)


def named_checks():
    x, cube = polynomial(2), polynomial(8)
    for taps, expected in NAMED.items():
        f = modulus(N,taps)
        y = cube
        for _ in range((N-1)//2):
            y = y*y % f
            y = y*y % f + cube
        require((y*y+y) % f == cube, "incorrect sparse elliptic lift")
        previous, current = f, y
        last_den, den = polynomial(0), polynomial(1)
        while current.degree() > (N-1)//2:
            quotient, remainder = divmod(previous,current)
            previous, current = current, remainder
            last_den, den = den, quotient*den+last_den
        if den.degree() < (N-1)//2:
            require(current*current+current*den+cube*den*den == f, "incorrect principal norm")
            code = 0
        else:
            require(previous*previous+previous*last_den+cube*last_den*last_den == x*f and last_den[0] == 1,
                    "incorrect residual-point norm")
            code = 1 if previous[0] else 2
        require(code == expected == tangent_character(f,x,y), "incorrect named elliptic component")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    native = parser.add_mutually_exclusive_group()
    native.add_argument("--backend", type=Path, help="compiled adjacent C++17 verifier")
    native.add_argument("--outcomes", type=Path, help="raw output of a completed native replay")
    parser.add_argument("--ntl-squares", action="store_true",
                        help="use generic NTL squaring for the complete half-trace calculation")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.ntl_squares and not args.backend:
        parser.error("--ntl-squares requires --backend")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    small_degrees()
    named_checks()
    print("All 268 small-degree irreducibles and the six named tangent resultants verified.")
    raw = gzip.decompress(ARCHIVE.read_bytes())
    text = gzip.decompress(SUPPORTS.read_bytes())
    require(hashlib.sha256(raw).hexdigest() == DIGEST and len(raw) == 639166 and
            hashlib.sha256(text).hexdigest() == SUPPORT_DIGEST, "incorrect archive or support catalogue")
    counts = [Counter(),Counter()]
    translate = [1]
    for _ in range(N):
        translate.append(translate[-1] ^ (translate[-1] << 1))
    chart_minimum, chart_witnesses = N, []
    seen = set()
    payload = bytearray()
    for i,row in enumerate(csv.DictReader(io.StringIO(text.decode("ascii")))):
        direct = tuple(int(row[k]) for k in "abc")
        for j,taps in enumerate((direct,tuple(N-e for e in reversed(direct)))):
            code = raw[2*i+j]
            translated = (N-1 in taps) ^ (N-1 in taps and N-2 in taps) ^ (N-3 in taps)
            require(code in (0,1,2,4,5,6) and bool(code & 4) == translated, "incorrect Newton trace")
            if translated:
                a,b,c = taps
                weight = (translate[N] ^ translate[a] ^ translate[b] ^ translate[c] ^ 1).bit_count()
                if weight < chart_minimum:
                    chart_minimum, chart_witnesses = weight, []
                if weight == chart_minimum:
                    chart_witnesses.append(taps)
            if taps in NAMED:
                require(code == NAMED[taps], "incorrect named census row")
                seen.add(taps)
            counts[j][code] += 1
            if args.backend:
                payload.extend(("%d %d %d\n" % taps).encode("ascii"))
    require(seen == NAMED.keys() and len(raw)==2*(i+1), "incomplete oriented support table")
    require(chart_minimum == 37 and chart_witnesses == [(22,197,1228)], "unexpected translated sparse chart")
    n_divisible = sum(t[0]+t[4] for t in counts)
    require(len(raw)*N == 785535014 and n_divisible*N == 261643039, "incorrect distinct point counts")
    if args.backend:
        command = [args.backend.resolve()]
        if args.ntl_squares:
            command.append("--ntl-squares")
        run = subprocess.run(command, input=payload, capture_output=True, check=True,
                             env=dict(os.environ, OMP_NUM_THREADS=str(args.jobs)))
        require(run.stdout == raw, "native polynomial-norm replay differs")
    elif args.outcomes:
        require(args.outcomes.read_bytes() == raw, "saved polynomial-norm replay differs")
    for side,table in enumerate(counts):
        print(("Direct","Reciprocal")[side], sorted(table.items()))
    print("Verified all 639,166 signed component records.")


if __name__ == "__main__":
    main()
