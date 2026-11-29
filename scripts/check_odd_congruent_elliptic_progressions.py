"""Check the genus-one progression classification and its degree-1229 specializations."""
from collections import Counter, defaultdict
import csv
import gzip
import json

from check_1229_sparse_frobenius import SUPPORTS
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N, check_known_order
from check_factor_base import DATA, modulus, polynomial
from check_quadratic_laurent_genus import Reduction
from check_quadratic_pentanomial_curves import canonical_shape, specializations

# For even s and at least three terms, the smaller of the two reflected starts k=s/2.
EXCEPTIONS = {
    (1,3): (-4,-3,-1), (1,4): (-4,-3), (1,5): (-4,), (1,6): (-3,), (1,7): (-4,),
    (3,4): (-6,), (7,3): (-8,), (9,3): (-12,),
}


def odd_part(x):
    return x // (abs(x) & -abs(x))


def genus_one(d, s, h):
    if h == 1:
        return s != 0 and abs(odd_part(s)) == 3
    if s % 2:
        return h == 2 and d == 1 and s in (-3,-1,1)
    k = s//2
    if h == 2:
        a, b = (k, k+d) if k % 2 else (k+d, k)
        if a < 0:
            a, b = -a, -b
        return ((a == 1 and b != 0 and odd_part(b) in (-1,3)) or
                (a == 3 and (b == 0 or odd_part(b) == 1)))
    return min(k, -k-d*(h-1)) in EXCEPTIONS.get((d,h), ())


def reduced_poles(d, s, h):
    support = set()
    for j in range(h):
        e = s+2*d*j
        if e:
            support.symmetric_difference_update({odd_part(e)})
    return support


def finite_checks():
    tested = 0
    for d in range(1,96,2):
        for s in range(-6*d-67, 6*d+68):
            for h in range(1,18):
                poles = reduced_poles(d,s,h)
                high = max(poles | {0})
                low = -min(poles | {0})
                conductor = high + bool(high) + low + bool(low)
                require(genus_one(d,s,h) == (conductor == 4), f"wrong progression {(d,s,h)}")
                tested += 1
    require(tested == 580176, "incomplete arithmetic audit")
    independent = 0
    for d in range(1,20,2):
        lower, upper = -4*d-30, 4*d+30
        reducer = Reduction(d, lower)
        principal_parts = {e: reducer.monomial(e) for e in range(lower, upper+1)}
        for s in range(lower, upper+1):
            for t in range(s+2*d, upper+1, 2*d):
                predicted = genus_one(d,s,(t-s)//(2*d))
                different = reducer.different_degree(principal_parts[s] ^ principal_parts[t])
                require(predicted == (different == 4), f"wrong local different at {(d,s,t)}")
                independent += 1
    require(independent == 5337, "incomplete second audit")
    print(f"{tested:,} progressions and {independent:,} independent local reductions verified.")


def bounded_shapes(n):
    out = set()

    def add(d, s, h):
        t = s+2*d*h
        if 2*d*h <= n and max(abs(s), abs(t)) <= 2*n:
            require(genus_one(d,s,h), "invalid shape generator")
            out.add(canonical_shape(d,s,t))

    for d in range(1, n//2+1, 2):
        for j in range((2*n).bit_length()):
            add(d, -3*(1 << j), 1)
            add(d, 3*(1 << j), 1)
    for s in (-3,-1,1):
        add(1, s, 2)
    for j in range(1, (2*n).bit_length()+1):
        for odd, even in [(1,-(1 << j)), (1,3 << j), (3,1 << j), (3,0)]:
            add(abs(odd-even), 2*min(odd,even), 2)
    for (d,h), starts in EXCEPTIONS.items():
        for k in starts:
            add(d, 2*k, h)
    return out


def elliptic_point(d, s, t, u, v, taps):
    field = modulus(N, taps)
    r = polynomial(2)
    T, Y = r.pow_mod(v, field), r.pow_mod(u % GROUP, field)
    B = 1 + T.pow_mod(d, field)
    require(B != 0 and (Y*Y+B*Y+T.pow_mod(s % GROUP,field)+T.pow_mod(t % GROUP,field)) % field == 0,
            "incorrect original quadratic point")
    w = Y*B.xgcd(field)[1] % field
    h = (t-s)//(2*d)
    for e in range(s,t,2*d):
        while e and e % 2 == 0:
            e //= 2
            w += T.pow_mod(e % GROUP, field)
    support = reduced_poles(d,s,h)
    require(support in ({-3}, {3}) and 0 not in range(s,t,2*d),
            "unexpected elliptic twist or reduced support")
    x = T if 3 in support else T.xgcd(field)[1] % field
    require((w*w+w+x**3) % field == 0, "incorrect elliptic point")


def main():
    finite_checks()
    archive = json.loads((DATA / "degree-1229-odd-congruent-elliptic-progressions.json").read_text())
    with gzip.open(SUPPORTS, "rt") as f:
        irreducibles = {tuple(int(row[k]) for k in "abc") for row in csv.DictReader(f)}
    supports = defaultdict(list)
    shapes = bounded_shapes(N)
    for d,s,t in sorted(shapes):
        for taps,u,v in specializations(N,(d,s,t)):
            pair = min(taps, tuple(N-e for e in reversed(taps)))
            supports[pair].append([d,s,t,u,v,list(taps)])
    survivors = sorted(irreducibles & supports.keys())
    receipt = {",".join(map(str,p)):supports[p] for p in survivors}
    require(archive == {"shapes":len(shapes), "supports":len(supports), "roots":receipt}
            and (len(shapes),len(supports),len(survivors)) == (3106,8134,9), "incorrect degree-1229 census")
    for p in survivors:
        check_known_order(modulus(N,p))
        require(len(supports[p]) == 1, "unexpected repeated presentation")
        elliptic_point(*supports[p][0])
    print("8,134 reciprocal supports, nine irreducibles, nine elliptic points and 36 prime-index checks verified.")


if __name__ == "__main__":
    main()
