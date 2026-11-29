"""Classify same-parity genus-one quadratic Laurent curves and verify their degree-1229 census."""
import argparse
import csv
import gzip
import json
import math
from collections import Counter

from check_1229_sparse_frobenius import SUPPORTS
from check_1229_three_prime_logarithms import require
from check_degree_1229 import N, check_known_order
from check_factor_base import DATA, modulus
from check_quadratic_laurent_genus import Reduction
from check_quadratic_mixed_genera import census, finite_conductor, polar_data
from check_quadratic_pentanomial_curves import canonical_shape
from check_sparse_root_models import irreducible_candidate, small_factors

ARCHIVE = DATA/"degree-1229-quadratic-elliptic-shapes.json"
# Noncongruent residues for odd d, up to T inversion.
NONCONGRUENT = (
    (3,-12,-8),(3,-12,2),(3,-12,4),(3,-12,14),
    (3,-8,0),(3,-8,2),(3,-8,6),(3,-8,14),(3,-4,-2),
    (3,-1,7),(3,0,2),(3,0,4),(3,1,3),(3,2,4),(9,-3,3),
)
EVEN_EXCEPTIONS = ((2,-3,-1),(2,-3,3),(2,-1,5),(4,1,5),(6,-3,3),(6,1,7))


def geometric_genus(d, s, t):
    """Return -1 for geometric disconnection. Exponents may have either parity."""
    while d%2 == s%2 == t%2 == 0:
        d, s, t = d//2, s//2, t//2
    if s > t:
        s, t = t, s
    left, right = polar_data(d,s), polar_data(d,t)
    ends = (left[1]^right[1]).bit_length() + (left[2]^right[2]).bit_length()
    if d%2 or (s-t)%2:
        finite = finite_conductor(d,left[0]^right[0])
    else:
        leading = 2*(d & -d)
        m = 2*d//leading
        delta = t-s
        aligned = math.gcd(m,delta)
        remaining = max(0,leading-(delta & -delta))
        finite = leading*(m-aligned)
        if remaining == 2:
            finite += 2*(aligned-math.gcd(aligned,s))
        else:
            finite += remaining*aligned
    return (finite+ends)//2-1


def admissible_shapes(bound):
    """Normalized shapes with d,t-s <= bound and |s|,|t| <= 2*bound."""
    rows = {}
    def add(d,s,t,family):
        if d > bound or t-s > bound or max(abs(s),abs(t)) > 2*bound:
            return
        shape = canonical_shape(d,s,t)
        if shape[1] == shape[2]:
            return
        require(geometric_genus(*shape) == 1, f"spurious genus-one shape {shape}")
        rows[shape] = family
    for shape in NONCONGRUENT:
        add(*shape,"odd noncongruent")
    for shape in EVEN_EXCEPTIONS:
        add(*shape,"even exceptional")
    for d in range(1,bound//2+1):
        m=3
        while m <= 4*bound:
            if d%2 or m%2:
                add(d,-m,2*d-m,"single monomial")
            m *= 2
    for h,starts in [(3,(-4,-3,-1)),(4,(-4,-3)),(5,(-4,)),(6,(-3,)),(7,(-4,))]:
        for k in starts:
            add(1,2*k,2*k+2*h,"long progression")
    for d,h,k in ((3,4,-6),(7,3,-8),(9,3,-12)):
        add(d,2*k,2*k+2*d*h,"long progression")
    for s in (-3,-1,1):
        add(1,s,s+4,"two monomials")
    # If s is even, the reduced two-term progression has exponents k,k+d.
    options=[(3,0)]
    m=2
    while m <= 4*bound:
        options.extend(((1,-m),(1,3*m),(3,m)))
        m *= 2
    for odd,even in options:
        k=min(odd,even)
        d=abs(odd-even)
        add(d,2*k,2*k+4*d,"two monomials")
    return rows


def local_check(dmax=30,radius=40):
    # Inversion may push an exponent beyond the initial asymmetric interval;
    # the classification bound also has to cover the difference t-s.
    shapes=admissible_shapes(2*(dmax+radius))
    verified=0
    for d in range(1,dmax+1):
        lo,hi=-radius,2*d+radius
        reducer=Reduction(d,lo)
        exact={j:reducer.monomial(j) for j in range(lo,hi+1)}
        for s in range(lo,hi):
            for t in range(s+1,hi+1):
                g=geometric_genus(d,s,t)
                require(2*(g+1)==reducer.different_degree(exact[s]^exact[t]),
                        f"incorrect conductor at {(d,s,t)}")
                if s%2 == t%2 and (d%2 or s%2):
                    require((g==1)==(canonical_shape(d,s,t) in shapes),
                            f"classification error at {(d,s,t)}")
                verified+=1
    return verified


def verify(direct):
    data=json.loads(ARCHIVE.read_text())
    with gzip.open(SUPPORTS,"rt") as fp:
        irreducibles={tuple(int(row[k]) for k in "abc") for row in csv.DictReader(fp)}
    shapes=admissible_shapes(N)
    pairs,hits=census(shapes,irreducibles)
    require(len(shapes)==data["admissible_shapes"] and len(pairs)==data["reciprocal_pairs"]
            and hits==data["irreducibles"],"same-parity census differs")
    for row in hits:
        check_known_order(modulus(N,tuple(row["taps"])))
    if direct:
        small=small_factors()
        require({key for key in pairs if irreducible_candidate(key, small)} ==
                {tuple(row["taps"]) for row in hits},"direct irreducibility census differs")
    print(f"{len(shapes)} admissible shapes, {len(pairs)} same-parity reciprocal pairs, "
          f"{len(hits)} irreducible. All pass the known-order tests.")
    print(f"Checked {local_check()} full local-conductor reductions.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct",action="store_true")
    args=parser.parse_args()
    verify(args.direct)
