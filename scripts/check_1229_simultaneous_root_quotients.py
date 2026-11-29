"""Verify one-place Product/Seroussi ratios and sparse-root factorizations in the generator field."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from check_1229_norm_height import sparse_root
from check_1229_power_images import split_log_table
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import DEGREE, mask_of


ARCHIVE = DATA / "degree-1229-simultaneous-root-quotients.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def conjugates(value, field):
    result = [value]
    for _ in range(1, DEGREE):
        result.append((result[-1]*result[-1]) % field)
    require((result[-1]*result[-1]) % field == value, "Frobenius failed to close")
    return result


def check_ratio_orbits(left, right, field):
    # Tr(v) is the top coefficient of I'(X)v(X) reduced modulo the monic modulus I.
    derivative = field.derivative()
    signatures = set()
    inverse = right.xgcd(field)[1] % field
    for numerator in conjugates(left, field):
        value = (numerator*inverse) % field
        square = (value*value) % field
        weighted = (value*derivative) % field
        signature = 0
        for _ in range(32):
            signature = 2*signature + int(weighted[DEGREE-1])
            weighted = (weighted*square) % field
        signatures.add(signature)
    require(len(signatures) == DEGREE, "repeated conjugacy signature")
    misses = {}
    for p in PRIMES:
        rows = conjugates(left.pow_mod(GROUP//p, field), field)
        target = right.pow_mod(GROUP//p, field)
        misses[p] = [t for t, value in enumerate(rows) if value == target]
    require(misses == {p: ([1084] if p == 36871 else []) for p in PRIMES}, "known-prime cancellations differ")


def check_places(rows, field, roots, logs):
    x = polynomial(2)
    base = x.pow_mod(KNOWN, field)
    root, other = roots
    inverse = other.xgcd(field)[1] % field
    left, right = (conjugates(value, field) for value in (root, inverse))
    cofactor_left, cofactor_right = (conjugates(value.pow_mod(KNOWN, field), field) for value in (root, inverse))
    prime_orbits = [(conjugates(root.pow_mod(GROUP//p, field), field),
                     conjugates(inverse.pow_mod(GROUP//p, field), field)) for p in PRIMES]
    checked = {}
    places = {}
    equations = []
    groups = defaultdict(list)
    for j, k, shift, word in rows:
        require(0 <= j < DEGREE and 0 <= k < DEGREE and shift >= 0, "invalid Frobenius shift")
        denominator = polynomial(int(word, 16))
        require(not denominator.is_zero() and denominator.degree() < DEGREE, "invalid denominator")
        multiplier = (denominator*x.pow_mod(shift, field)) % field
        ratio = (left[j]*right[k]) % field
        numerator = (ratio*multiplier) % field
        unknown = []
        offset = -shift
        for side, sign in [(numerator, 1), (denominator, -1)]:
            for f, multiplicity in side.factor()[1]:
                mask = mask_of(f)
                if mask not in logs:
                    require(sign == 1 and multiplicity == 1 and f.degree() in (1180, 1200),
                            "unexpected factor outside the numerical table")
                    unknown.append(f)
                    continue
                if mask not in checked:
                    exponent = logs[mask]
                    require(f.pow_mod(KNOWN, field) == base.pow_mod(exponent, field), "incorrect fixed log")
                    checked[mask] = exponent
                offset += sign*int(multiplicity)*checked[mask]
        require(len(unknown) == 1, "the equation must have exactly one terminal place")
        place = unknown[0]
        mask = mask_of(place)
        require(mask not in places, "repeated place")
        projected = place.pow_mod(KNOWN, field)
        offset %= COFACTOR
        require((projected*base.pow_mod(offset, field)) % field ==
                (cofactor_left[j]*cofactor_right[k]) % field,
                "projected sparse-root equation failed")
        powers = tuple(place.pow_mod(GROUP//p, field) for p in PRIMES)
        # The fixed smooth factor equals the sparse-root quotient divided by this place.
        require(gcd(offset, COFACTOR) == 1 and
                all(value != (l[j]*r[k]) % field for value,(l,r) in zip(powers, prime_orbits, strict=True)),
                "the smooth quotient is not primitive")
        require(all(not value.is_one() for value in powers), "place misses a known prime")
        places[mask] = place.degree()//20
        groups[j,k].append((offset, powers))
        equations.append((pow(2, (j-k)%DEGREE, COFACTOR), offset*pow(2, -k, COFACTOR)%COFACTOR))
    product = 1
    for (a,b), (c,d) in combinations(equations, 2):
        if a == c:
            product = product*(b-d)%COFACTOR
    for (a,b), (c,d), (e,f) in combinations(equations, 3):
        if len({a,c,e}) == 3:
            product = product*((a-e)*(d-f)-(c-e)*(b-f))%COFACTOR
    require(gcd(product, COFACTOR) == 1, "some unknown prime admits three coincident zero logs")
    quotient_indices = Counter()
    for bucket in groups.values():
        for (u, powers), (v, others) in combinations(bucket, 2):
            require(gcd(u-v, COFACTOR) == 1, "a repeated direction lacks a unit offset difference")
            index = prod(prime for prime,a,b in zip(PRIMES,powers,others,strict=True) if a == b)
            quotient_indices[index] += 1
    require(quotient_indices == {1:2583,46703:2}, "incorrect same-direction order indices")
    fixed = Counter(places[m] for m,row in zip(places,rows,strict=True) if row[:2] == [871,695])
    require(fixed == {59:8,60:64}, "wrong fixed-direction degree counts")
    return dict(sorted(Counter(places.values()).items())), len(set(a for a,b in equations)), quotient_indices[1]


def check_two_place(row, field, root, logs):
    p,q,u,v = [polynomial(int(row[key],16)) for key in
               ("numerator_place","denominator_place","numerator_small","denominator_small")]
    j = row["frobenius"]
    h = row["generator_power"]
    x = polynomial(2)
    require(h >= 0 and p.degree() == 800 and q.degree() == 400 and irreducible(p) and irreducible(q) and 0 <= j < DEGREE,
            "wrong two-place degrees or Frobenius index")
    require((root.pow_mod(1 << j, field)*x.pow_mod(h, field)*q*v-p*u) % field == 0, "two-place Seroussi equation failed")
    offset = -h
    base = x.pow_mod(KNOWN, field)
    for small, sign in [(u,1),(v,-1)]:
        for factor, e in small.factor()[1]:
            exponent = logs[mask_of(factor)]
            require(factor.pow_mod(KNOWN,field) == base.pow_mod(exponent,field), "wrong small-factor logarithm")
            offset += sign*int(e)*exponent
    require(gcd(offset,COFACTOR) == 1 and
            all(u.pow_mod(GROUP//p,field) != (v*x.pow_mod(h,field)).pow_mod(GROUP//p,field) for p in PRIMES),
            "two-place offset misses full order")
    return (p*q.xgcd(field)[1]) % field, offset % COFACTOR


def check_profile(name, row, field, root, backend):
    places = [polynomial(int(s, 16)) for s in row["places"]]
    j = row["frobenius"]
    require(len(places) == 3 and len(set(row["places"])) == 3 and all(irreducible(p) for p in places), "invalid factors")
    require(0 <= j < DEGREE and (root.pow_mod(1 << j, field)*(places[1]*places[2])) % field == places[0],
            "three-place sparse-root equation failed")
    degrees = [p.degree() for p in places]
    require(all(d%20 == 0 for d in degrees), "relative degrees are not integral")
    print(f"{name}: three-place degrees {[d//20 for d in degrees]}", flush=True)
    if backend is None:
        return
    request = [str(mask_of(field))]
    request.extend(f"{mask_of(p)} {i}" for p,i in zip(places,row["lines"],strict=True))
    proc = subprocess.run([str(backend.resolve()), "expand-lines"], input="\n".join(request)+"\n",
                          text=True, capture_output=True, check=True)
    children = defaultdict(dict)
    for line in proc.stdout.splitlines():
        parent, child, source, compact = map(int, line.split())
        require(child not in children[parent] and source >= 0 and compact >= 0 and source+compact,
                "invalid elimination multiplicity")
        children[parent][child] = source, compact
    signs = [1,-1,-1]
    support = Counter()
    for p, sign in zip(places, signs, strict=True):
        m = mask_of(p)
        edges = children.pop(m)
        require(len(edges) == 1029 and all(c.bit_length()-1 == p.degree()//2 for c in edges)
                and Counter(edges.values()) == {(1,0):1025,(0,1):4}, "incorrect quadratic elimination")
        for child, (source, compact) in edges.items():
            support[child] += sign*(source-1024*compact)
    actual = Counter((c.bit_length()-1)//20 for c,v in support.items() if v%COFACTOR)
    require(not children and dict(actual) == {int(d):n for d,n in row["child_degrees"].items()},
            "wrong signed child census")
    print(f"{name}: verified dyadic child counts {dict(sorted(actual.items()))}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--whole-root-only", action="store_true",
                        help="verify both Seroussi initializers without the 136-place ratio family")
    args = parser.parse_args()
    data = json.loads(ARCHIVE.read_text())
    field_mask, logs = split_log_table()
    field = polynomial(field_mask)
    roots = {name: sparse_root(name, field) for name in ("product","seroussi")}
    if not args.whole_root_only:
        check_ratio_orbits(*roots.values(), field)
        histogram, directions, quotients = check_places(data["one_place"], field, roots.values(), logs)
        require(histogram == {int(k):v for k,v in data["relative_degrees"].items()}
                and directions == data["directions"] and quotients == data["primitive_quotients"], "incorrect family totals")
        print(f"1229 distinct quotient orbits. Single-place degrees {histogram}, {directions} directions, "
              f"{quotients} primitive quotients within identical sparse-root equations.", flush=True)
    a, u = check_two_place(data["two_place"], field, roots["seroussi"], logs)
    b, v = check_two_place(data["additional_two_place"], field, roots["seroussi"], logs)
    exponent = 1 << ((data["two_place"]["frobenius"]-data["additional_two_place"]["frobenius"]) % DEGREE)
    b = b.pow_mod(exponent,field)
    require(gcd(exponent*v-u,COFACTOR) == 1 and all(a.pow_mod(GROUP//p,field) != b.pow_mod(GROUP//p,field)
            for p in PRIMES), "the two aligned 40/20 place quotients do not give a primitive element")
    print("Both 40/20 place ratios together generate the full group.",flush=True)
    for name,row in data["three_place"].items():
        check_profile(name, row, field, roots[name], args.dyadic)


if __name__ == "__main__":
    main()
