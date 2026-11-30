"""Verify every quadratic-constant pole and the resulting literal degree-44 reduction.

Run with CPython 3.11, NumPy and python-flint. --norm-backend optionally replays
the independent NTL norm check from check_1229_height_two_norm_bank.cpp.
"""
import argparse
from collections import Counter
import json
from math import gcd
from pathlib import Path
import struct

import numpy as np

from check_1229_height_two import binary_polynomial
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import product
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_forty_four_projective import binary_coordinate, matrix_form, squarings
from check_1229_seroussi_large_places import Q, bits, packed, read_model, unpack
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def binary_basis(values):
    pivots = {}
    for i, value in enumerate(values):
        v, code = packed(value), 1 << i
        while v and v.bit_length() in pivots:
            row, mask = pivots[v.bit_length()]
            v ^= row
            code ^= mask
        require(v != 0, 'dependent constant basis')
        pivots[v.bit_length()] = v, code

    def restrict(value):
        v, code = packed(value), 0
        while v:
            require(v.bit_length() in pivots, 'value outside the quadratic constants')
            row, mask = pivots[v.bit_length()]
            v ^= row
            code ^= mask
        return code
    return restrict


def constant_norm_polynomial(z, bar, parent):
    """Norm of (U+z)(U+bar)/(z+bar) from B_22 to B_2, fixing U."""
    ring = parent.context()
    invtrace = (z+bar).inverse_mod(parent)
    quadratic = [z*bar*invtrace % parent, ring.one(), invtrace]
    coeffs = [ring.one()]
    for _ in range(11):
        out = [ring.zero() for _ in range(len(coeffs)+2)]
        for j, a in enumerate(coeffs):
            for k, b in enumerate(quadratic):
                out[j+k] += a*b
        coeffs = [v % parent for v in out]
        quadratic = [squarings(v, 20, parent) for v in quadratic]
    return coeffs


def norm_survivors(gamma, gamma_bar, beta, beta_bar, parent):
    ring = parent.context()
    x = ring.gen()
    period = Q*Q-1
    for j in range(2, 442):
        seed = binary_coordinate(j, x, parent).pow_mod(((1 << 440)-1)//period, parent)
        if all(seed.pow_mod(period//r, parent) != 1 for r in (3, 5, 11, 31, 41)):
            break
    else:
        raise ArithmeticError('no primitive quadratic constant found')
    basis = [ring.one()]
    for _ in range(19):
        basis.append(basis[-1]*seed % parent)
    restrict = binary_basis(basis)
    modulus = (1 << 20) | restrict(basis[-1]*seed % parent)
    powers = np.empty(period, dtype=np.int32)
    v = 1
    for j in range(period):
        powers[j] = v
        v <<= 1
        if v > period:
            v ^= modulus
    require(v == 1 and len(np.unique(powers)) == period, 'incorrect quadratic constants')
    indices = np.arange(period, dtype=np.int32)
    log = np.full(period+1, -1, dtype=np.int32)
    log[powers] = indices

    def evaluate(z, bar):
        coeffs = [restrict(c) for c in constant_norm_polynomial(z, bar, parent)]
        values = np.zeros(period+1, dtype=np.int32)
        values[-1] = coeffs[0]
        for j, c in enumerate(coeffs):
            if c:
                values[:-1] ^= powers[(j*indices+log[c]) % period]
        require(np.all(values != 0), 'vanishing norm denominator at a quadratic constant')
        return log[values]

    ids, = np.nonzero((evaluate(gamma, gamma_bar)-evaluate(beta, beta_bar)) % (Q-1) == 0)
    masks = np.append(powers, 0)[ids]
    return [sum((b for j,b in enumerate(basis) if int(m) >> j & 1), ring.zero()) for m in masks]


def prescribed_line(w, v, wbar, vbar, pole, parent, trace_basis):
    ring = parent.context()
    kappa = (w+wbar)*(v+vbar).inverse_mod(parent) % parent
    inverse = kappa.inverse_mod(parent)
    # Hilbert 90. The weighted trace has rank one over B on the norm-one locus.
    for y in trace_basis:
        z, a = y, ring.zero()
        for _ in range(22):
            a += z
            z = squarings(z, 10, parent)*inverse % parent
        if z != y:
            return None
        if not a.is_zero():
            break
    else:
        raise ArithmeticError('zero weighted trace on a spanning set')
    aq = squarings(a, 10, parent)
    require(aq == a*kappa % parent, 'incorrect multiplicative lift')
    delta = (a*w+aq*v) % parent
    require(delta == (a*wbar+aq*vbar) % parent, 'additive target outside B_22')
    terms = [delta]
    for _ in range(21):
        terms.append(squarings(terms[-1], 10, parent))
    if sum(terms, ring.zero()) != 0:
        return None
    for y in trace_basis:
        coeffs = [y]
        for _ in range(21):
            coeffs.append(squarings(coeffs[-1], 10, parent))
        tr = sum(coeffs, ring.zero())
        if tr != 0:
            break
    else:
        raise ArithmeticError('zero relative trace on a spanning set')
    prefix, b = ring.zero(), ring.zero()
    for c, term in zip(coeffs, terms, strict=True):
        b += c*prefix
        prefix += term
    b = b*tr.inverse_mod(parent) % parent
    require(squarings(b, 10, parent)+b == delta, 'incorrect additive lift')
    if pole is None:
        return [a, b, ring.zero(), ring.one()]
    return [b, (a+b*pole) % parent, ring.one(), pole]


def find_line(parent, scalars):
    ring = parent.context()
    x = ring.gen()
    xbar = squarings(x, 220, parent)
    gamma = squarings(x, 430, parent)
    beta = scalars[6]*(x*x+x+scalars[246]).inverse_mod(parent)
    gbar, bbar = (squarings(v, 220, parent) for v in (gamma, beta))
    # The traces of the B-basis 1,x,...,x^43 span the quadratic trace image B_22.
    y, ybar = ring.one(), ring.one()
    trace_basis = [ring.one()]
    for _ in range(1, 44):
        y, ybar = y*x % parent, ybar*xbar % parent
        trace_basis.append(y+ybar)
    require(prescribed_line(beta, x, bbar, xbar, None, parent, trace_basis) is None,
            'unexpected pencil through infinity')
    poles = norm_survivors(gamma, gbar, beta, bbar, parent)
    require(len(poles) == 1036, 'incorrect multiplicative norm census')
    lines = []
    for pole in poles:
        w, wb = ((z+pole).inverse_mod(parent) for z in (beta,bbar))
        v, vb = (squarings((z+pole).inverse_mod(parent), 10, parent) for z in (gamma,gbar))
        matrix = prescribed_line(w, v, wb, vb, pole, parent, trace_basis)
        if matrix is not None:
            lines.append(matrix)
    require(len(lines) == 1, 'incorrect additive-trace census')
    matrix, = lines
    A, B, C, D = matrix_form(matrix, 10, parent)
    require(((A*x+B)*beta+C*x+D) % parent == 0 and C != 0, 'wrong compact incidence')
    # The monic compact cubic has quadratic target and third root 1+D/C+x+xbar.
    residual = 1 + D*C.inverse_mod(parent) % parent + x + xbar
    require(((A*residual+B)*scalars[6]+(C*residual+D)*
             (residual*residual+residual+scalars[246])) % parent == 0, 'wrong compact root')
    return matrix, residual


def place(z, parent):
    ring = parent.context()
    orbit = [z]
    while True:
        z = squarings(z, 10, parent)
        if z == orbit[0]:
            break
        require(len(orbit) < 22, 'point outside B_22')
        orbit.append(z)
    coeffs = [ring.one()]
    for v in orbit:
        new = [w*v % parent for w in coeffs] + [ring.zero()]
        for j, w in enumerate(coeffs):
            new[j+1] += w
        coeffs = new
    require(all(w.degree() <= 0 for w in coeffs), 'nonrational minimal polynomial')
    return ring([w[0] for w in coeffs])


def check(backend):
    model, field, scalars, _, _ = read_model()
    ring = field.context()
    literal = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    mask, = [int(v,16) for d,e,v in literal['factors'] if (d,e) == (44,1)]
    parent = unpack(mask, ring, scalars)
    matrix, residual = find_line(parent, scalars)
    print('1,048,576 finite poles, 1,036 norm survivors, one subline. Infinity fails.',flush=True)
    a,b,c,d = matrix
    source = []
    for t in [*scalars, None]:
        top, bottom = (d,c) if t is None else (b+d*t, a+c*t)
        require(bottom != 0, 'unexpected infinity in the successful source')
        source.append(place(top*bottom.inverse_mod(parent) % parent, parent))
    compact = place(residual, parent)
    require(Counter(f.degree() for f in source) == {2:1,22:1024} and compact.degree()==22 and
            len({packed(f) for f in [*source,compact]})==1026, 'incorrect signed place counts')
    quadratic, = [f for f in source if f.degree()==2]
    require(packed(quadratic)==0x1cafaa, 'wrong quadratic pole orbit')
    x = ring.gen()
    h = x*x+x+scalars[246]
    lhs = (parent*compact % field).pow_mod(Q,field)
    rhs = product([f**(22//f.degree()) for f in source]) % field
    require(lhs == scalars[1021]*h.pow_mod(22*Q,field)*rhs % field, 'original signed identity failed')
    print('Verified Q^11, 1,024 distinct degree-22 sources, one degree-22 compact and unit [1021].',flush=True)
    receipt = json.loads((DATA/'degree-1229-seroussi-forty-four-quadratic-pole.json').read_text())
    label = packed(quadratic) % (Q*Q)
    index, = [i for i,(v,) in enumerate(struct.iter_unpack('<I',labels())) if v==label]
    exponent = cofactor_exponents(BASE_LOGS)[index]
    binary, anchor = binary_field()
    coord = int(receipt['source']['coordinate'],16)
    z = polynomial(coord)
    multiplier = (z*anchor.xgcd(binary)[1] % binary).pow_mod(11,binary)
    for r, value, e in ((receipt['source'],z,exponent),
                        (receipt['multiplier'],multiplier,11*(exponent-1)%COFACTOR)):
        require(mask_of(value)==int(r['coordinate'],16) and int(r['cofactor_log'])==e and
                gcd(e,COFACTOR)==1 and value.pow_mod(KNOWN,binary)==anchor.pow_mod(KNOWN*e,binary) and
                all(value.pow_mod(GROUP//p,binary)!=1 for p in PRIMES), 'incorrect primitive multiplier')
    # Embed the binary H-coordinate in the literal E and compare with the ten-conjugate norm.
    g = binary_polynomial(int(model['certified_generator_hex'],16),ring) % field
    embedded = binary_polynomial(coord,ring).compose_mod(g,field)
    require(embedded == quadratic.pow_mod(((1 << 12290)-1)//GROUP,field), 'original norm coordinate failed')
    if backend is not None:
        native_checks(backend,model,{packed(quadratic):(coord,exponent)})
    print('The quadratic norm and the absorbed multiplier both have index one.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norm-backend',type=Path)
    check(parser.parse_args().norm_backend)
