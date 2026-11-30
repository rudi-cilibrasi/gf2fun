"""Classify binary multiples of weight at most four and degree at most 4096.

Compile check_1229_four_term_multiples.cpp with C++17, -O3 and -fopenmp.
Pass the executable as the positional argument. Use --verify-output FILE to
check an existing native report against the exact divisibility tests. Requires
python-flint 0.9.0, SymPy and NumPy.
"""
import argparse
from collections import defaultdict
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from check_1229_frobenius_height import read_supports
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_three_point_sparse_pullbacks import R, X, mask_polynomial, require
from make_witnesses import remainder

N = 1229
HEIGHT = 4096
# One normalized support per reciprocal pair, after removing common squares.
FOUR_TERMS = {
    (62, 93, 124): (217, 1353, 2458),
    (145, 435, 542): (542, 1015, 2603),
    (166, 249, 332): (581, 1561, 2458),
    (204, 306, 357): (765, 1637, 2458),
    (310, 609, 919): (609, 620, 1539),
}


def support_mask(support):
    return sum(1 << i for i in support)


def native(backend, n, limit, taps):
    with TemporaryFile('w+') as source:
        print(n, limit, file=source)
        for row in taps:
            print(*row, file=source)
        source.seek(0)
        result = subprocess.run([backend.resolve()], stdin=source, capture_output=True,
                                text=True, check=True)
    return result.stdout


def exact_hits(output, n, limit, taps):
    lines = output.splitlines()
    require(lines.pop() == f'checked {len(taps)}', 'incomplete native output')
    hits = defaultdict(list)
    for line in lines:
        i, a, b, c = map(int, line.split())
        require(0 <= i < len(taps) and n <= c <= limit and 0 <= a <= b < c
                and (a == 0 or a < b) and ((a | b | c) & 1), 'invalid candidate')
        row = taps[i]
        q = tuple(t for t in (a, b, c) if t)
        f = support_mask((0, *row, n))
        if remainder(support_mask((0, *q)), f) == 0:
            hits[row].append(q)
    return dict(hits)


def control(backend):
    n, limit = 5, 40
    row = (1, 2, 4)
    f = support_mask((0, *row, n))
    require(mask_polynomial(f).is_irreducible(), 'invalid control modulus')
    found = exact_hits(native(backend, n, limit, [row]), n, limit, [row])
    expected = [q for size in (1, 2, 3) for q in combinations(range(1, limit+1), size)
                if any(i % 2 for i in q) and remainder(support_mask((0, *q)), f) == 0]
    require(sorted(found[row]) == sorted(expected) and {len(q) for q in expected} == {1, 2, 3},
            'small exhaustive control differs')


def pair_counts():
    result = []
    for terms in FOUR_TERMS.values():
        span = (0, *terms)
        differences = set()
        total = 0
        while span[-1] <= HEIGHT:
            for a, b in combinations(span, 2):
                require(b-a not in differences, 'overlapping pair differences')
                differences.add(b-a)
            total += HEIGHT+1-span[-1]
            span = tuple(2*i for i in span)
        result.append(comb(HEIGHT+1, 2)-3*total)
    require(result == [8385739, 8386174, 8385739, 8385739, 8379925], 'pair counts differ')


def poly(taps):
    return mask_polynomial(support_mask(taps))


def cube_image(taps):
    # Norm from r^3 = s, including the mixed term of the cubic norm.
    a, b, c = [poly(t//3 for t in taps if t % 3 == i) for i in range(3)]
    return a**3 + X*b**3 + X**2*c**3 + X*a*b*c


def canonical_fraction(value, field):
    u, v = field, value
    b, d = R.zero(), R.one()
    while v.degree() > N//2:
        q, rem = divmod(u, v)
        u, v = v, rem
        b, d = d, b+q*d
    require(d.degree() <= N//2 and (value*d) % field == v, 'incorrect rational reconstruction')
    return v, d


def check_inverse(k, source, field, start, expected):
    numerator, denominator = start
    root = numerator * denominator.inverse_mod(field) % field
    require(source.is_irreducible() and field.degree() == N and field.is_irreducible()
            and source.compose_mod(root, field).is_zero() and root.pow_mod(k, field) == X,
            'incorrect inverse power model')
    require(canonical_fraction(root, field) == start, 'incorrect unshifted inverse')
    value = root
    best, witnesses = N, []
    for shift in range(N):
        u, v = canonical_fraction(value, field)
        height = max(u.degree(), v.degree())
        if height < best:
            best, witnesses = height, []
        if height == best:
            witnesses.append((shift, u, v))
        value = value*value % field
    require(value == root and witnesses == [expected], 'incorrect minimum over conjugates')
    shift, u, v = expected
    require(root.pow_mod(1 << shift, field)*v % field == u and gcd(k, GROUP) == 1,
            'field power at the optimum differs')
    return best


def inverse_maps():
    r7 = poly((0, 166, 249, 332, N))
    s7 = poly((0, 332, 726, 1089, N))
    p = poly((0, 83, 223))
    h7 = check_inverse(7, r7, s7, (p, X**351), (9, p, X**278))
    taps3 = (0, 310, 609, 919, N)
    h3 = check_inverse(3, poly(taps3), cube_image(taps3),
                       (X**207, poly((0, 203, 513))),
                       (1228, (1+X**155)*(1+X**203), X**308))
    require((h7, h3) == (278, 358), 'unexpected optimal heights')
    print('Minimum inverse heights across all conjugates: seventh power 278, cube 358.')


def rational_coordinate(rows):
    atlas = set(rows)
    atlas.update(tuple(N-j for j in reversed(taps)) for taps in rows)
    pairs = [(u, (N-u)//2) for u in range(1, N//3+1, 2)]
    require(len(pairs) == 205 and [(u, v) for u, v in pairs
            if tuple(sorted((u, 3*u, v))) in atlas] == [(145, 542)], 'unexpected rational chart')
    f = poly((0, 145, 435, 542, N))
    w = X**687+X**290
    p = X**3+X+1
    field = X**542*(1+X)**687+p**145
    require(field.degree() == N and field.is_irreducible() and sum(bool(c) for c in field) == 155
            and field.compose_mod(w, f).is_zero(), 'incorrect degree-1229 parameter')
    t = X*(1+X)
    y = p*(1+X).inverse_mod(field) % field
    require(t.compose_mod(w, f) == X**145 and y.compose_mod(w, f) == X**542,
            'incorrect inverse formulas')
    require((t*(1+y)) % field == X**4 and (t**3+(1+X)**4*(1+y)) % field == 0,
            'incorrect subgroup transfer')
    for value in (X, 1+X, p, t, y, 1+y):
        require(all(not value.pow_mod(GROUP//prime, field).is_one() for prime in PRIMES)
                and not value.pow_mod(KNOWN, field).is_one(), 'parameter order tests failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--verify-output', type=Path)
    args = parser.parse_args()
    control(args.backend)
    rows = read_supports()
    output = (args.verify_output.read_text() if args.verify_output
              else native(args.backend, N, HEIGHT, rows))
    found = exact_hits(output, N, HEIGHT, rows)
    require(found == {taps: [q] for taps, q in FOUR_TERMS.items()}, 'degree-1229 census differs')
    pair_counts()
    inverse_maps()
    rational_coordinate(rows)
    print(f'{len(rows)} reciprocal pairs. Exactly {len(found)} have distance four through degree {HEIGHT}.')


if __name__ == '__main__':
    main()
