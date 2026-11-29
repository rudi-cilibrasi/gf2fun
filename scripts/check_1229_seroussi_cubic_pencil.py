"""Replay a quadratic pencil on an actual degree-300 Seroussi factor."""

import argparse
from collections import Counter
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_cubic_constant_descent import field_context
from check_1229_sieved_quotients import require, verify_quotient
from check_degree_1229 import KNOWN
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def twist(f, steps):
    return f.context()([c.frobenius(steps) for c in f.coeffs()])


def coefficient_norm(f):
    """Double the number of consecutive coefficient conjugates at each step."""
    result = f
    length = 1
    for bit in bin(100)[3:]:
        result *= twist(result, length)
        length *= 2
        if bit == '1':
            result *= twist(f, length)
            length += 1
    require(length == 100 and all(c.is_zero() or c.is_one() for c in result.coeffs()),
            "coefficient norm did not descend to the prime field")
    mask = sum(int(c.is_one()) << i for i, c in enumerate(result.coeffs()))
    return polynomial(mask)


def norm_factors(f):
    require(not f.is_zero(), "zero pencil member")
    factors = coefficient_norm(f).factor()[1]
    result = Counter({mask_of(p): int(m) for p, m in factors})
    require(sum((mask.bit_length()-1)*e for mask, e in result.items()) == 100*f.degree(),
            "incomplete factorization of coefficient norm")
    return result


def product_tree(factors):
    while len(factors) > 1:
        products = [factors[i]*factors[i+1] for i in range(0, len(factors)-1, 2)]
        if len(factors) % 2:
            products.append(factors[-1])
        factors = products
    return factors[0]


def verify_provenance(backend, modulus, parents, row, cert):
    """Rebuild both half-degree sources, including any signed cancellation."""
    jobs = [(p, s) for (p, _), s in zip(parents, row['halving_steps'], strict=True)]
    request = '\n'.join([str(mask_of(modulus)), *(f'{p} {s}' for p, s in jobs)])+'\n'
    proc = subprocess.run([str(backend.resolve()), 'expand-lines'], input=request,
                          text=True, check=True, capture_output=True)
    counts = {p: {} for p, s in jobs}
    for line in proc.stdout.splitlines():
        parent, child, source, residual = map(int, line.split())
        require(parent in counts and child not in counts[parent] and min(source, residual) >= 0
                and source+residual > 0, "malformed half-degree expansion")
        counts[parent][child] = (source, residual)
    target = int(cert['child'], 16)
    for p, s in jobs:
        edges = counts[p]
        half = (p.bit_length()-1)//2
        require(sum((m.bit_length()-1)*a for m, (a, b) in edges.items()) == 1025*half and
                sum((m.bit_length()-1)*b for m, (a, b) in edges.items()) == 4*half,
                "incomplete half-degree expansion")
        expected = (1, 0) if p == int(cert['parent'], 16) else (0, 0)
        require(edges.get(target, (0, 0)) == expected, "incorrect signed parent incidence")
    require((cert['source_multiplicity'], cert['residual_multiplicity']) == (1, 0),
            "unexpected Seroussi child exponent")


def expansion(cert, modulus, *, split_source_profile=None):
    field_mask = int(cert['field_modulus'], 16)
    require(field_mask.bit_length() == 101 and irreducible(polynomial(field_mask)),
            "invalid field of constants")
    field, ring = field_context(100, field_mask)
    t = ring.gen()

    def element(value):
        n = int(value, 16)
        require(0 <= n < 1 << 100, "noncanonical coefficient")
        return field([(n >> i) & 1 for i in range(n.bit_length())])

    def poly(key):
        require(len(cert[key]) == 3, "wrong coefficient list length")
        return ring([element(v) for v in cert[key]])

    a, b, p = poly('a'), poly('b'), t**3+poly('cubic')
    require(a.degree() == b.degree() == 2 and a.gcd(b).is_one(), "degenerate pencil")
    if split_source_profile is not None:
        require(b[2].is_one() and b[1].is_zero() and not a[1].is_zero(),
                "split-source denominator must be a monic square")
        pole = b[0].sqrt()
        delta = a(pole) / a[1]**2
        trace = sum((delta.frobenius(10*j) for j in range(10)), field.zero())
        require(not delta.is_zero() and trace.is_zero() and int((delta*a[2]).trace()) == 0,
                "a quadratic source member does not split")
    child = coefficient_norm(p)
    require(mask_of(child) == int(cert['child'], 16) and child.degree() == 300
            and irreducible(child), "wrong cubic norm")

    generator = element(cert['subfield_generator'])
    require(generator**1023 == 1 and all(generator**(1023//p) != 1 for p in (3, 11, 31)),
            "bad subfield generator")
    source = [a, b]
    coefficient = field.one()
    for _ in range(1023):
        source.append(a+b*coefficient)
        coefficient *= generator
    require(product_tree(source) == a**1024*b+a*b**1024, "source pencil product fails")

    h0, h1 = t**5+t**2+1, t**3+t

    def pullback(f):
        return f[0]*h1**2+f[1]*h0*h1+f[2]*h0**2

    compact = pullback(a)*twist(b, 10)+pullback(b)*twist(a, 10)
    residual, rem = divmod(compact, p)
    require(rem.is_zero(), "cubic does not divide compact side")
    factors = residual.factor()[1]
    profile = sorted(f.degree() for f, m in factors for _ in range(m))
    expected = [1, 1, 1, 2, 2, 2] if split_source_profile is None else split_source_profile
    require(profile == expected and all(m == 1 for _, m in factors),
            "residual is not the claimed squarefree split")
    source_counts = Counter()
    for member in source:
        source_counts.update(norm_factors(member))
    if split_source_profile is not None:
        require(all(100 % (m.bit_length()-1) == 0 for m in source_counts),
                "the expanded source has a nonlinear factor over the constant field")
    residual_counts = Counter()
    for f, m in factors:
        for mask, multiplicity in norm_factors(f).items():
            residual_counts[mask] += multiplicity*m

    signed = source_counts.copy()
    for mask, multiplicity in residual_counts.items():
        signed[mask] -= 1024*multiplicity
    # Two denominator clearings and the 100 coefficient conjugates, at g^1024.
    for h, m in polynomial(10).factor()[1]:
        signed[mask_of(h)] += 200*1024*m
    signed = {mask: e for mask, e in signed.items() if e}
    bounds = [200] if split_source_profile is None else [100, *(100*j for j in profile)]
    require(all(any(d % (mask.bit_length()-1) == 0 for d in bounds) for mask in signed),
            "a norm factor lies outside the claimed degree bound")

    x = polynomial(2)
    y = x.pow_mod(1024, modulus)
    require((polynomial(10).compose_mod(y, modulus)*x-polynomial(37).compose_mod(y, modulus))
            % modulus == 0, "wrong orientation of the q=1024 coordinate")
    left, right = child.pow_mod(1024, modulus), polynomial(1)
    for mask, e in signed.items():
        power = polynomial(mask).pow_mod(abs(e), modulus)
        if e > 0:
            right = right*power % modulus
        else:
            left = left*power % modulus
    require(left == right and not left.is_zero(), "signed full-field identity failed")
    return signed, source_counts, residual_counts


def degree_counts(counts):
    return dict(sorted(Counter(mask.bit_length()-1 for mask in counts).items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, help='write hex binary masks and signed exponents')
    parser.add_argument('--dyadic', type=Path,
                        help='rebuild both degree-600 expansions with compiled scripts/degree_1229_dyadic.cpp')
    args = parser.parse_args()
    cert = json.loads((DATA/'degree-1229-seroussi-cubic-pencil.json').read_text())
    quotients = json.loads((DATA/'degree-1229-sieved-quotients.json').read_text())
    model = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    modulus = polynomial(int(model['modulus_hex'], 16))
    require(int(quotients['model_modulus_hex'], 16) == mask_of(modulus)
            and model['q'] == 1024 and (model['h0_mask'], model['h1_mask']) == (37, 10)
            and modulus.degree() == 1229 and irreducible(modulus), "wrong common field")
    row = quotients['roots']['seroussi']
    parents = verify_quotient('seroussi', row, modulus, polynomial(2).pow_mod(KNOWN, modulus))
    require(parents[0] == (int(cert['parent'], 16), 30), "wrong Seroussi numerator")
    if args.dyadic:
        verify_provenance(args.dyadic, modulus, parents, row, cert)
        print("Verified occurrence in both signed degree-600 expansions.", flush=True)
    signed, source, residual = expansion(cert, modulus)
    lines = ''.join(f'{mask:#x} {e}\n' for mask, e in sorted(signed.items()))
    digest = hashlib.sha256(lines.encode()).hexdigest()
    require(digest == cert['signed_sha256'], 'signed binary expansion differs from archive')
    print('Source binary factors by degree:', degree_counts(source))
    print('Compact residual binary factors by degree:', degree_counts(residual))
    print('Distinct signed binary factors by degree:', degree_counts(signed))
    print('Maximum relative degree:', max((m.bit_length()-1)//gcd(m.bit_length()-1, 20) for m in signed))
    print('Full-field identity verified. Signed rows SHA256:', digest)
    if args.export:
        args.export.write_text(lines)


if __name__ == '__main__':
    main()
