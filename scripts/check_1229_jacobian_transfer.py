"""Verify the F32 Jacobian model and the theta ratios in the Seroussi field.

Build the companion C++ with NTL and OpenMP. Pass that executable to this file
under uv run --no-project --with numpy --with python-flint==0.9.0 python.
For the complete orbit comparison, add --scan --sparse-cache PATH --reference-cache PATH.
Missing caches are regenerated from the archived support and reference tables.
"""

import argparse
import hashlib
import json
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_factor_base_orders import read_table
from check_1229_partner_differences import CACHE_DIGEST
from check_1229_power_transfers import write_input, write_supports
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

N = 1229
SER = (1 << N) + (1 << 15) + 69
REFERENCE_DIGEST = "b1c7541580d402f989b6c0d8341184b2cb20c3530a596a49416ba9e6a746f960"
F32 = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 0, 1, 0, 0, 1]), var="z")
R = fq_default_poly_ctx(F32)
X = R.gen()
EL = [F32([a >> j & 1 for j in range(5)]) for a in range(32)]
H = X**3 + X + 1
F = H * (EL[2]*X + EL[5]*X**2)


def count_points():
    # Adjoin omega with omega^2=omega+1 to the binary degree-five field.
    def coefficient(v):
        return sum(int(c) << i for i, c in enumerate(v.to_list()))
    table = [[coefficient(a*b) for b in EL] for a in EL]

    def mul(a, b):
        x, y, z, w = a % 32, a // 32, b % 32, b // 32
        return (table[x][z] ^ table[y][w]) + 32*(table[x][w] ^ table[y][z] ^ table[y][w])

    def power(x, e):
        a = 1
        while e:
            if e % 2:
                a = mul(a, x)
            x = mul(x, x)
            e //= 2
        return a

    counts = []
    for d in (5, 10):
        size = 1 << d
        total = 2  # the two points at infinity
        for t in range(size):
            h = mul(mul(t,t),t) ^ t ^ 1
            if not h:
                raise ArithmeticError("unexpected rational branch point")
            rhs = mul(mul(2,t) ^ mul(5,mul(t,t)), power(h, size-2))
            tr = rhs
            for _ in range(1, d):
                tr = mul(tr, tr) ^ rhs
            if tr not in (0, 1):
                raise ArithmeticError("invalid binary trace")
            total += 2*(1-tr)
        counts.append(total)
    a, b = counts
    if counts != [38,1078] or (a*a+b)//2-32 != N:
        raise ArithmeticError("wrong Jacobian order")


def add(left, right):
    """Add finite degree-two divisors. Reject exceptional interpolation charts."""
    if left is None:
        return right
    if right is None:
        return left
    u, v = left
    s, t = right
    if u == s:
        if v != t:
            if (v+t+H) % u == 0:
                return None
            raise ValueError("overlapping interpolation points")
        common, inv, _ = H.xgcd(u)
        if common != 1:
            raise ValueError("vertical tangent")
        norm, remainder = divmod(v*v+H*v+F, u)
        if remainder != 0:
            raise ArithmeticError("invalid input divisor")
        chord = v+u*((norm*inv) % u)
    else:
        common, inv, _ = u.xgcd(s)
        if common != 1:
            raise ValueError("overlapping interpolation points")
        chord = v+u*(((v+t)*inv) % s)
    other, remainder = divmod(chord*chord+H*chord+F, u*s)
    if remainder != 0:
        raise ArithmeticError("chord norm is not divisible by the two input divisors")
    if other.degree() != 2:
        raise ValueError("the result meets infinity")
    other = other.monic()
    return other, (chord+H) % other


def divisor_key(pair):
    if pair is None:
        return None
    return tuple(tuple(tuple(map(int,a.to_list())) for a in p.coeffs()) for p in pair)


def fiber_labels(translation):
    # A multiple missing from this affine chart can be skipped. For each
    # subsequent multiple try all earlier bounded decompositions until one works.
    powers = [None, translation]
    for i in range(2, N+1):
        for j in range(1, i//2+1):
            if powers[j] is False or powers[i-j] is False:
                continue
            try:
                result = add(powers[j], powers[i-j])
            except ValueError:
                continue
            powers.append(result)
            break
        else:
            powers.append(False)
    if powers[-1] is not None:
        raise ArithmeticError("translation order failed")
    back = {divisor_key(t):i for i,t in enumerate(powers[:-1]) if t is not False}
    labels = {}
    for s in range(32):
        points = [j for j in range(32) if EL[j]**2+H(EL[s])*EL[j] == F(EL[s])]
        if not points:
            continue
        pair = []
        for j in points:
            if s == 0 and j != 0:
                pair.append(0)
                continue
            chord = X*(EL[2] if s == 0 else EL[j]/EL[s])
            pair.append(back[divisor_key((X*(X+EL[s]),chord))])
        labels[s] = pair
    if len(labels) != 18 or any(len(v) != 2 or sum(v) % N != 245 for v in labels.values()):
        raise ArithmeticError("incomplete finite fibers or incorrect pair sum")
    return labels


def binary_coordinate(mask):
    # Evaluate the lifted binary polynomial at t=r+z in the basis 1,z,...,z^4.
    def multiply_r(v):
        return 2*v ^ (SER if v >> (N-1) else 0)
    a = b = c = d = e = 0
    for i in range(mask.bit_length()-1, -1, -1):
        a,b,c,d,e = (multiply_r(a)^e^((mask >> i)&1), multiply_r(b)^a,
                     multiply_r(c)^b^e, multiply_r(d)^c, multiply_r(e)^d)
    if any((b,c,d,e)):
        raise ArithmeticError("norm outside the binary Seroussi field")
    return a


def point_and_norms(backend):
    data = json.loads((DATA / "degree-1229-jacobian-lang.json").read_text())
    coeffs = [int(a,16) for key in ("u","v") for a in data[key]]
    tu, tv = data["translation_u"], data["translation_v"]
    args = " ".join(map(str,[*coeffs,*tu,*tv]))
    result = subprocess.run([backend,"point"],input=args,text=True,capture_output=True,check=True)
    values = {s:polynomial(binary_coordinate(t)) for s,t in
              (map(int,line.split()) for line in result.stdout.splitlines())}
    labels = fiber_labels((X**2+R([EL[i] for i in tu]), R([EL[i] for i in tv])))
    if labels.keys() != values.keys():
        raise ArithmeticError("incorrect norm fibers")
    field = polynomial(SER)
    pairs = list(combinations(sorted(values),2))
    first, second = pairs[0]
    inverse = {s:t.xgcd(field)[1] for s,t in values.items()}
    anchor = values[first]*inverse[second] % field
    if mask_of(anchor) != int(data["anchor_in_seroussi"],16):
        raise ArithmeticError("incorrect anchor")
    if any(anchor.pow_mod(GROUP//p,field) == 1 for p in PRIMES) or anchor.pow_mod(KNOWN,field) == 1:
        raise ArithmeticError("anchor order projections failed")
    delta = {s:sum(pow(32,-i,GROUP) for i in pair) % GROUP for s,pair in labels.items()}
    exponent = pow((delta[first]-delta[second]) % GROUP,-1,GROUP)
    generator = anchor.pow_mod(exponent,field)
    for s,v in values.items():
        if generator.pow_mod((delta[s]-delta[second]) % GROUP,field) != v*inverse[second] % field:
            raise ArithmeticError("finite-fiber logarithm identity failed")
    values_for_weights = [mask_of(values[s]*inverse[t] % field) for s,t in pairs]
    args = "\n".join(map(str,[SER,*values_for_weights]))
    weights = subprocess.run([backend,"weights"],input=args,text=True,capture_output=True,check=True)
    if tuple(map(int,weights.stdout.split())) != (153,553,659):
        raise ArithmeticError("unexpected finite-fiber weights")
    print("Verified the Lang point, 153 common-order finite-fiber ratios, and their weights 553 through 659.")
    return mask_of(generator)


def prepare(cache, digest, command, write_stream):
    if not cache.exists():
        with tempfile.TemporaryDirectory(dir=cache.parent) as session, tempfile.TemporaryFile("w+") as stream:
            write_stream(stream)
            stream.seek(0)
            staging = Path(session) / "cache.bin"
            subprocess.run([*command,staging],stdin=stream,check=True)
            if hashlib.sha256(staging.read_bytes()).hexdigest() != digest:
                raise ArithmeticError("regenerated cache digest differs")
            staging.replace(cache)
    if hashlib.sha256(cache.read_bytes()).hexdigest() != digest:
        raise ArithmeticError("invalid cache digest")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend",type=Path)
    parser.add_argument("--scan",action="store_true")
    parser.add_argument("--sparse-cache",type=Path)
    parser.add_argument("--reference-cache",type=Path)
    options = parser.parse_args()
    backend = options.backend.resolve()
    count_points()
    generator = point_and_norms(backend)
    if options.scan:
        with tempfile.TemporaryDirectory() as session:
            sp = options.sparse_cache or Path(session)/"sparse.bin"
            rf = options.reference_cache or Path(session)/"references.bin"
            def sparse(stream):
                print(KNOWN,file=stream)
                write_supports(stream)
            def references(stream):
                print(KNOWN,file=stream)
                write_input(stream)
            prepare(sp,CACHE_DIGEST,[backend,"build"],sparse)
            prepare(rf,REFERENCE_DIGEST,[backend,"build-reference"],references)
            args = f"{SER} {generator} {KNOWN} {read_table()[0]} 2"
            scan = subprocess.run([backend,"scan",sp,rf],input=args,text=True,
                                  stdout=subprocess.PIPE,check=True)
            if scan.stdout.strip() != "Verified 377610 ordered ratios against both projected catalogues.":
                raise ArithmeticError("incomplete projected comparison")
            print("377,610 ordered theta ratios have no matching projected trace in either catalogue.")


if __name__ == "__main__":
    main()
