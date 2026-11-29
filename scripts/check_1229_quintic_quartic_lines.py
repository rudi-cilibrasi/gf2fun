"""Enumerate all ordinary q-sublines for the mixed Seroussi quartic using Singular and python-flint.

Use the compiled degree_1229_dyadic.cpp as --backend. The optional --joint checks
intersections with all 4,995 eligible rows from the two quintic starting equations.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import json
from pathlib import Path
import subprocess

from check_1229_cubic_constant_descent import field_context
from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_quintic_alternate_quartic import ALTERNATE, QUARTIC
from check_1229_quintic_mixed_frontier import quartic
from check_1229_quintic_rank_two_curve import SINGULAR
from check_1229_seroussi_quintic_pencil import require
from check_factor_base import DATA


def coefficients(value):
    return sum(int(v) << i for i, v in enumerate(value.to_list()))


def normalize(values):
    unit = next(v for v in values if not v.is_zero())
    return tuple(v/unit for v in values)


def circle_for_line(index, backend, field):
    search = subprocess.run([str(backend.resolve()), 'find-lines', str(index-1), '1'],
                            input=f'{QUARTIC}\n', text=True, check=True, capture_output=True)
    target, found, *matrix = map(int, search.stdout.split())
    require((target, found) == (QUARTIC, index) and len(matrix) == 4, 'wrong line index')
    a, b, c, d = [field([(v >> j) & 1 for j in range(v.bit_length())]) for v in matrix]
    require(all(v.frobenius(40) == v for v in (a,b,c,d)) and a*d != b*c, 'invalid line projectivity')
    u, v, s, t = [h.frobenius(10) for h in (a,b,c,d)]
    return normalize((a*s+c*u, b*s+d*u, a*t+c*v, b*t+d*v))


def coordinates(basis):
    """Express a fixed-field coefficient in the supplied forty binary basis elements."""
    pivots = {}
    for i, value in enumerate(basis):
        h, lift = coefficients(value), 1 << i
        while h and h.bit_length() in pivots:
            image, vector = pivots[h.bit_length()]
            h, lift = h ^ image, lift ^ vector
        require(h, 'dependent constant-field basis')
        pivots[h.bit_length()] = h, lift

    def split(value):
        h, lift = coefficients(value), 0
        while h:
            image, vector = pivots[h.bit_length()]
            h, lift = h ^ image, lift ^ vector
        return tuple((lift >> (10*j)) & 1023 for j in range(4))
    return split


def scalar_equations(field, v, w, basis, split, powers):
    """Form the fourth semilinear iterate at v+t*w, with four F_q coordinates of t."""
    zero = field.zero()
    identity = [[{(): field.one()},{}],[{},{(): field.one()}]]
    terms = identity
    variables = ('t','x','y','z')
    for s in range(4):
        # Y^q=(cY+d)/(aY+b) for source coefficients (a,b,c,d).
        chart = []
        for h in (2,3,0,1):
            linear = {(): v[h].frobenius(10*s)}
            linear.update({(i,): (basis[i]*w[h]).frobenius(10*s) for i in range(4)})
            chart.append(linear)
        new = [[defaultdict(field.zero) for _ in range(2)] for _ in range(2)]
        for i, k, j in product(range(2), repeat=3):
            for monomial, coeff in chart[2*i+k].items():
                for other, value in terms[k][j].items():
                    new[i][j][tuple(sorted(monomial+other))] += coeff*value
        terms = new
    for monomial, value in terms[1][1].items():
        terms[0][0][monomial] += value
    logarithms = {split(value)[0]: j for j, value in enumerate(powers)}
    require(len(logarithms) == 1023, 'incorrect Singular scalar generator')
    polynomials = []
    for condition in (terms[0][0], terms[0][1], terms[1][0]):
        require(condition.get((), zero).is_zero(), 'first known circle fails the fourth iterate')
        for k in range(4):
            monomials = []
            for index, value in sorted(condition.items()):
                c = split(value)[k]
                if c:
                    monomials.append('*'.join(['1' if c == 1 else f'u^{logarithms[c]}',
                                               *(variables[j] for j in index)]))
            if monomials:
                polynomials.append('+'.join(monomials))
    return polynomials


def rational_points(singular, equations, powers, basis, field):
    slices = ['t=0;runSlice();'] + [f't=u^{i};runSlice();' for i in range(1023)]
    program = SINGULAR+'\nproc runSlice(){ideal J='+','.join(equations+['w'])+';solve(J);}\n'
    result = subprocess.run([singular, '-q'], input=program+'\n'.join(slices)+'\nquit;\n', text=True,
                            capture_output=True, check=True)
    require('ERROR' not in result.stdout and '?' not in result.stdout, 'Singular computation failed')

    def decode(s):
        if s in ('0','1'):
            return field(int(s))
        require(s.startswith('u'), 'unrecognized Singular coordinate')
        return powers[int(s[1:] or '1')]

    points, counts = [], {}
    observed = Counter()
    for line in result.stdout.splitlines():
        row = line.split()
        if row[:1] == ['SLICE']:
            _, t, dimension, number = row
            require(int(dimension) == 5 and t not in counts, 'unexpected slice degree or duplicate')
            counts[t] = int(number)
        if row[:1] == ['HIT']:
            _, t, x, y, z, w = row
            require(w == '0', 'unfixed dummy variable')
            observed[t] += 1
            points.append(sum((b*decode(s) for b, s in zip(basis, (t,x,y,z))), field.zero()))
    require(len(counts) == 1024 and all(observed[t] == n for t,n in counts.items())
            and len({coefficients(s) for s in points}) == len(points) == 1035, 'incomplete affine census')
    return points


def census(backend, singular, indices):
    field, ring = field_context(80, QUARTIC)
    alpha, t = field.gen(), ring.gen()
    target = (t+alpha)*(t+alpha.frobenius(40))
    h0, h1 = t**5+t**2+1, t**3+t
    circles = {i: circle_for_line(i, backend, field) for i in indices}
    v, w = circles[31], circles[172]
    require(v != w and alpha.frobenius(40) != alpha and h1.gcd(target).degree() == 0,
            'invalid projective pencil basis')
    # H1 and T*H1 are independent modulo the irreducible quadratic over its half field.
    def compact(row):
        a, b, c, d = row
        return (a*t+c)*h0+(b*t+d)*h1
    require(all((compact(row) % target).is_zero() for row in (v, w)), 'pencil misses target')
    conway = ring([(0x46F >> j) & 1 for j in range(11)])
    u = min((v for v, _ in conway.roots()), key=coefficients)
    powers = [u**i for i in range(1023)]
    beta = alpha+alpha.frobenius(40)
    basis = [beta**j for j in range(4)]
    split = coordinates([b*u**i for b in basis for i in range(10)])
    equations = scalar_equations(field, v, w, basis, split, powers)
    points = rational_points(singular, equations, powers, basis, field)
    candidates = [tuple(a+b*s for a,b in zip(v,w)) for s in points]+[w]
    found = set()
    for row in candidates:
        a,b,c,d = row
        require(a*d != b*c, 'singular point on the scalar locus')
        rest, rem = divmod(compact(row), target)
        require(rem.is_zero() and not rest.is_zero(), 'invalid compact residual')
        roots = [(s, e) for s,e in rest.roots() if s.frobenius(40) == s]
        if sum(e for _,e in roots) == rest.degree():
            require(len(roots) == rest.degree() == 4, 'unexpected split residual multiplicity or degree')
            found.add(tuple(map(coefficients, normalize(row))))
    require(len(found) == len(indices) == 62 and found == {tuple(map(coefficients, row)) for row in circles.values()},
            'split pencils differ from the index archive')
    print('Enumerated 1,036 ordinary quartic circles. Exactly 62 have a totally split compact residual.', flush=True)


def check_joint(backend, indices, jobs):
    from check_1229_quintic_support_minimum import rows_for_cubic, starting_equation

    model, _ = read_table()
    known = fixed_masks()
    owner, signed = {}, {}
    for index in indices:
        row = quartic(QUARTIC, index, backend, model)
        unknown = {p:e for p,e in row.items() if e and p not in known}
        require(len(unknown) == 1029 and unknown.keys().isdisjoint(owner)
                and all(p.bit_length() == 41 and e in (1,-1024) for p,e in unknown.items()),
                'quartic alternatives have unexpected shared or missing factors')
        owner.update(dict.fromkeys(unknown, index))
        signed[index] = unknown
    hits = Counter()
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for name,width in [('direct',4),('mixed',2)]:
            demands, base, _ = starting_equation(name, backend)
            if name == 'mixed':
                base.update({p:1024*e for p,e in signed[31].items()})
            require(not any(base[p] for p in owner), 'quartic option intersects an initial label')
            group_hits = 0
            for p, choices in zip(sorted(demands), pool.map(rows_for_cubic, sorted(demands)), strict=True):
                for _, cubic in choices:
                    overlap = cubic.keys() & owner.keys()
                    require(len(overlap) <= 1, 'two common masks in one cubic row')
                    for h in overlap:
                        i = owner[h]
                        require(demands[p]*cubic[h] == 1 and -1024*signed[i][h] != -1,
                                'terminal exponents could cancel')
                        hits[i] += 1
                        group_hits += 1
            require(group_hits == width, 'unexpected quartic/cubic intersections')
    require(len(hits) == 6 and max(hits.values()) == 1 and ALTERNATE in hits,
            'quartic line meets multiple cubic alternatives')
    print('The 63,798 distinct quartic labels meet four direct and two mixed cubic rows, one label apiece.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path, required=True)
    parser.add_argument('--singular', default='Singular')
    parser.add_argument('--joint', action='store_true', help='also compare every eligible cubic alternative')
    parser.add_argument('--jobs', default=4, type=int)
    args = parser.parse_args()
    indices = json.loads((DATA/'degree-1229-quintic-quartic-lines.json').read_text())
    require(indices == sorted(set(indices)) and len(indices) == 62 and args.jobs > 0, 'incorrect index archive')
    census(args.backend, args.singular, indices)
    if args.joint:
        check_joint(args.backend, indices, args.jobs)


if __name__ == '__main__':
    main()
