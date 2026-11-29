"""Verify the degree-1229 Seroussi quadratic descents in the binary q=256 model.

Build the accompanying C++17 backend and pass --backend to replay the three
anchor counts and 48 exact field identities. Add --matrix-dir DIR to regenerate
and match the 839,323 rows (about 852 MiB). Requires python-flint.
"""

import argparse
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_factor_base import DATA, polynomial


def field_context(n, modulus=None):
    if modulus is None:
        field = fq_default_ctx(2, n, var="z")
    else:
        binary = fmpz_mod_poly_ctx(2)([(modulus >> i) & 1 for i in range(n+1)])
        field = fq_default_ctx(modulus=binary, var="z")
    return field, fq_default_poly_ctx(field)


def actual_targets(modulus, root):
    """Collect the factors of relative degree two among all reduced conjugates."""
    t = polynomial(2)
    targets = {}
    largest = (0, 0, 0)
    current = root
    for j in range(1229):
        small = (t.pow_mod(1 << 48, current)+t).gcd(current)
        for p, _ in small.factor()[1]:
            if p.degree() in (16, 48):
                mask = sum(int(a) << i for i, a in enumerate(p))
                targets.setdefault(mask, j)
        rest = current
        while small.degree() > 0:
            rest = rest // small
            small = rest.gcd(small)
        if rest.degree() == 0:
            raise ArithmeticError("a complete unshifted representation was found")
        covered = current.degree()-rest.degree()
        if covered > largest[0]:
            largest = (covered, j, current.degree())
        current = current.pow_mod(2, modulus)
    if current != root:
        raise ArithmeticError("the Frobenius orbit does not close")
    return targets, largest


def nullspace(equations, field):
    rows = [list(row) for row in equations]
    pivots = []
    for col in range(4):
        i = len(pivots)
        pivot = next((j for j in range(i, len(rows)) if not rows[j][col].is_zero()), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        z = rows[i][col]
        rows[i] = [v/z for v in rows[i]]
        for j in range(len(rows)):
            if j != i:
                z = rows[j][col]
                rows[j] = [v+z*w for v, w in zip(rows[j], rows[i])]
        pivots.append(col)
    basis = []
    for i in range(4):
        if i in pivots:
            continue
        v = [field.zero()]*4
        v[i] = field.one()
        for j, k in enumerate(pivots):
            v[k] = rows[j][i]
        basis.append(v)
    return basis


def conjugate(m, j):
    return [v.frobenius(j) for v in m]


def adjugate(m):
    a, b, c, d = m
    return [d, b, c, a]


def multiply(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return [a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h]


def map_polynomials(t):
    return t**6+t**5+t**2+t+1, t**2


def norm_factors(roots, ring):
    factors = Counter()
    for z, mult in roots:
        if z.frobenius(24) != z:
            raise ArithmeticError("root outside the cubic constant extension")
        conjugate = z
        p = ring.one()
        while True:
            p *= ring.gen()+conjugate
            conjugate = conjugate.frobenius()
            if conjugate == z:
                break
        if any(not (c.is_zero() or c.is_one()) for c in p.coeffs()):
            raise ArithmeticError("minimal polynomial is not binary")
        mask = sum((not c.is_zero()) << i for i,c in enumerate(p.coeffs()))
        factors[mask] += mult*(24//p.degree())
    return factors


def product_mod(factors, modulus):
    v = polynomial(1)
    for mask, multiplicity in factors.items():
        v = v * polynomial(mask).pow_mod(multiplicity, modulus) % modulus
    return v


def verify_identity(H, ring, modulus, target=None):
    """Reconstruct the actual finite source and numerator roots, then take norms."""
    a, b, c, d = H
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    source = c*t**257+d*t**256+a*t+b
    roots = source.roots()
    if len(roots) != source.degree() or source.degree() not in (256,257):
        raise ArithmeticError("projective source does not split")
    left = norm_factors(roots, ring)
    compact = (c*t+a)*h0+(d*t+b)*h1
    target_part = polynomial(1)
    if target is not None:
        mask, quadratic = target
        compact, remainder = divmod(compact, quadratic)
        if remainder:
            raise ArithmeticError("the terminal quadratic does not divide the numerator")
        target_part = polynomial(mask).pow_mod(48//(mask.bit_length()-1), modulus)
    roots = compact.roots()
    if sum(e for _, e in roots) != compact.degree():
        raise ArithmeticError("compact cofactor does not split")
    right = norm_factors(roots, ring)
    numerator = target_part * product_mod(right, modulus) % modulus
    denominator = polynomial(4).pow_mod(24*256, modulus)
    if numerator.pow_mod(256, modulus) != denominator * product_mod(left, modulus) % modulus:
        raise ArithmeticError("the unprojected degree-1229 field identity failed")
    return len(left.keys() | right.keys())


def terminal(mask, field, ring, modulus):
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    p = ring([(mask >> i) & 1 for i in range(mask.bit_length())])
    alpha = p.roots()[0][0]
    beta = alpha.frobenius(24)
    r = h0(alpha)/h1(alpha)
    condition = [r, field.one(), r*alpha, alpha]
    linear = [(z+z.frobenius(24))/(alpha+beta) for z in condition]
    constant = [z+alpha*b for z, b in zip(condition, linear)]
    basis = nullspace((constant, linear), field)
    if len(basis) != 2 or any(z.frobenius(24) != z for row in basis for z in row):
        raise ArithmeticError("incorrect pencil-parameter line")
    forms = []
    for equation in (constant, linear):
        dual = conjugate(equation, 16)
        coeff = [[sum((u*v for u, v in zip(multiply(adjugate(a), conjugate(adjugate(b),8)), dual)),
                      field.zero()) for b in basis] for a in basis]
        forms.append((ring([coeff[0][0],coeff[1][0]]),ring([coeff[0][1],coeff[1][1]])))
    (a,b),(c,d) = forms
    resultant = a*d+b*c
    if not resultant or resultant.degree() > 2:
        raise ArithmeticError("the stated ordinary quadratic resultant is unavailable")
    candidates = [basis[1]]
    for z, _ in resultant.roots():
        if z.frobenius(24) == z:
            candidates.append([x+z*y for x,y in zip(*basis)])
    count = 0
    hits = []
    quadratic = (t+alpha)*(t+beta)
    for H in candidates:
        a,b,c,d = H
        if (a*d+b*c).is_zero():
            continue
        norm = multiply(conjugate(H,16), multiply(conjugate(H,8),H))
        if norm[0] != norm[3] or not norm[1].is_zero() or not norm[2].is_zero():
            continue
        count += 1
        compact, remainder = divmod((c*t+a)*h0+(d*t+b)*h1, quadratic)
        if remainder or not compact:
            raise ArithmeticError("compact numerator did not contain the target")
        roots = compact.roots()
        if (sum(e for _,e in roots) == compact.degree()
                and all(z.frobenius(24) == z for z,_ in roots)):
            hits.append(verify_identity(H, ring, modulus, (mask, quadratic)))
    return count, hits


def coefficient_norm(poly, degree):
    ring = poly.context()
    result = ring.one()
    for _ in range(degree):
        result *= poly
        poly = ring([z.frobenius() for z in poly.coeffs()])
    if any(not (c.is_zero() or c.is_one()) for c in result.coeffs()):
        raise ArithmeticError("coefficient norm left the prime field")
    return polynomial(sum((not c.is_zero()) << i for i,c in enumerate(result.coeffs())))


def check_degree_sixteen(inputs, one_row_hits, modulus):
    field, ring = field_context(8)
    t = ring.gen()
    h0,h1 = map_polynomials(t)
    values = [field([(i>>j)&1 for j in range(8)]) for i in range(256)]
    def bits(z):
        return sum(int(v)<<i for i,v in enumerate(z.to_list()))
    square = [bits(v*v) for v in values]
    seen, masks = set(), {}
    rows = []
    orbit_count = 0
    for a in range(256):
        d = a^1
        product = 1^a^square[a]
        for b in range(256):
            if not b and product:
                continue
            choices = (bits(values[product]/values[b]),) if b else range(256)
            for c in choices:
                matrix = (a,b,c,d)
                if matrix in seen:
                    continue
                orbit_count += 1
                conjugated = matrix
                while conjugated not in seen:
                    seen.add(conjugated)
                    conjugated = tuple(square[v] for v in conjugated)
                numerator = (values[c]*t+values[a])*h0+(values[d]*t+values[b])*h1
                factors = numerator.factor()[1]
                if any(p.degree()>3 for p,e in factors):
                    continue
                unknown = Counter()
                for p,e in factors:
                    if p.degree()!=2:
                        continue
                    key = tuple(bits(z) for z in p.coeffs())
                    if key not in masks:
                        prime = coefficient_norm(p,8)
                        if prime.degree()!=16 or prime.factor()[1]!=[(prime,1)]:
                            raise ArithmeticError("invalid norm of a relative quadratic")
                        masks[key] = sum(int(z)<<i for i,z in enumerate(prime))
                    unknown[masks[key]] += e
                if unknown:
                    rows.append((matrix,unknown))
    direct = {next(iter(terms)) for _,terms in rows if len(terms)==1}
    solved = {}
    while True:
        previous = len(solved)
        for matrix, terms in rows:
            missing = terms.keys()-solved.keys()
            if len(missing)==1:
                p = missing.pop()
                if gcd(terms[p], (1<<1229)-1)!=1:
                    raise ArithmeticError("not a unit pivot")
                solved[p]=(matrix,terms)
        if len(solved)==previous:
            break
    additional = inputs.keys() & (solved.keys()-one_row_hits.keys())
    if ((len(seen),orbit_count,len(rows),len(direct),len(solved)) != (65792,8264,1409,699,911)
            or additional != {0x150eb,0x1c889,0x1df45,0x1fdb3}):
        raise ArithmeticError("incorrect collective degree-16 reduction")
    # Recheck the relations supporting the four additional actual input reductions in H.
    checked = set()
    def replay(p):
        matrix, terms = solved[p]
        if matrix in checked:
            return
        a,b,c,d = (values[v] for v in matrix)
        source = c*t**257+d*t**256+a*t+b
        numerator = (c*t+a)*h0+(d*t+b)*h1
        left = coefficient_norm(source,8) % modulus
        right = coefficient_norm(numerator,8).pow_mod(256,modulus)
        if right != left*polynomial(4).pow_mod(8*256,modulus)%modulus:
            raise ArithmeticError("collective relation failed direct field verification")
        checked.add(matrix)
        for q in terms.keys()-{p}:
            replay(q)
    for p in additional:
        replay(p)
    print("Reduced 911 degree-16 labels by substitution, including ten actual Seroussi inputs.", flush=True)


def check_terminals(record, modulus):
    x = polynomial(2)
    y = x.pow_mod(256, modulus)
    if (y.pow_mod(6,modulus)+y.pow_mod(5,modulus)+y*y+y+1-x*y*y) % modulus:
        raise ArithmeticError("invalid Frobenius coordinate")
    inputs = None
    for name, taps, expected in (("product", (27,50,77), (89,24,1228)),
                                ("seroussi", (2,6,15), (93,224,1228))):
        root = polynomial(int(record["sparse_root_hex"][name],16))
        if (root.pow_mod(1229,modulus)+sum((root.pow_mod(i,modulus) for i in taps), polynomial(1))) % modulus:
            raise ArithmeticError("incorrect sparse-root embedding")
        targets, largest = actual_targets(modulus, root)
        if largest != expected:
            raise ArithmeticError("incorrect maximum compatible degree")
        if name == "seroussi":
            inputs=targets
    field, ring = field_context(48)
    counts = Counter()
    hits = {}
    for mask in inputs:
        pencils, found = terminal(mask, field, ring, modulus)
        counts[(mask.bit_length()-1,pencils,len(found))] += 1
        if found:
            hits[mask] = (inputs[mask],found)
    expected = {(16,0,0):46,(16,2,0):28,(16,2,1):6,(48,0,0):13,(48,1,0):1,(48,2,0):11,(48,2,1):1}
    target = 0x11ccadf5e544b
    if (counts != expected or hits.get(target)!=(512,[262])
            or sorted(n for _,sizes in hits.values() for n in sizes) != [90]*5+[91,262]):
        raise ArithmeticError(f"unexpected terminal classification {counts} {hits}")
    if inputs.get(0x17aa0d74dcae3)!=55 or 0x17aa0d74dcae3 in hits:
        raise ArithmeticError("incorrect degree-48 control")
    print("Verified all 106 quadratic inputs, seven completely split eliminations and their field identities.", flush=True)
    check_degree_sixteen(inputs,hits,modulus)


def check_samples(executable, modulus):
    result = subprocess.run([executable,"sample"], text=True, capture_output=True, check=True)
    field, ring = field_context(24, 0x100001b)
    t = ring.gen()
    h0,h1 = map_polynomials(t)
    y0 = field.gen()
    y1 = y0.frobenius(8)
    counts, samples = {}, set()
    for line in result.stdout.splitlines():
        tag, first, value = line.split()
        first, value = int(first), int(value)
        if tag == "anchor":
            if first in counts: raise ValueError("duplicate anchor count")
            counts[first]=value
            continue
        if tag != "sample" or (first,value) in samples: raise ValueError("incorrect sample record")
        samples.add((first,value))
        alpha, lam = (field([(v>>i)&1 for i in range(24)]) for v in (first,value))
        u,v = alpha.frobenius(16),h0(alpha)/h1(alpha)
        M = [lam*y1+y0,lam*y1*u+y0*v,lam+1,v+lam*u]
        H = multiply(adjugate(conjugate(M,8)),M)
        verify_identity(H,ring,modulus)
    if counts != {12345:23514,12346:23078,12347:23373} or Counter(a for a,_ in samples)!={a:16 for a in counts}:
        raise ArithmeticError("incorrect anchor counts or sample sizes")
    print("Replayed three complete parameter scans and independently verified 48 split septics in the degree-1229 field.", flush=True)


def check_matrix(executable, directory, jobs):
    directory.mkdir(parents=True, exist_ok=True)
    anchors=list(range(12345,12381))
    def batch(part):
        subprocess.run([executable,"collect",directory,*map(str,part)],capture_output=True,check=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(batch, (anchors[i::jobs] for i in range(jobs))))
    result=subprocess.run([executable,"match",directory],text=True,capture_output=True,check=True)
    if result.stdout.strip()!="matrix 839323 221539646 3 699251":
        raise ArithmeticError(f"unexpected matrix or matching {result.stdout}")
    print("Matched all 699,251 normalized columns across 839,323 rows and 221,539,646 nonzero entries.", flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="compiled anchor and matrix backend")
    parser.add_argument("--matrix-dir",type=Path,help="regenerate and match the full matrix")
    parser.add_argument("--jobs",type=int,default=4)
    args=parser.parse_args()
    if args.matrix_dir is not None and args.backend is None: parser.error("--matrix-dir requires --backend")
    if not 1 <= args.jobs <= 36: parser.error("--jobs must be between 1 and 36")
    record=next(row for row in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if row["q"]==256)
    modulus=polynomial(int(record["modulus_hex"],16))
    if modulus.degree()!=1229 or modulus.factor()[1]!=[(modulus,1)]: raise ArithmeticError("invalid binary model modulus")
    if sum(1<<gcd(j,24) for j in range(24))//24!=699252: raise ArithmeticError("incorrect binary orbit count")
    check_terminals(record,modulus)
    if args.backend is not None:
        check_samples(args.backend.resolve(),modulus)
        if args.matrix_dir is not None: check_matrix(args.backend.resolve(),args.matrix_dir,args.jobs)


if __name__=="__main__":
    main()
