"""Test all binary rational Frobenius maps of degree at most five on small powers
of all irreducible degree-1229 pentanomial roots. Run from the repository root:

uv run --no-project --with numpy --with python-flint==0.9.0 \
    python scripts/check_1229_power_map_relations.py
"""
import argparse
import json
from functools import cache

import numpy as np

from check_1229_sparse_frobenius import CONTROL, DEGREE, SplitFibers, polynomial, support_table
from check_trinomial_density import field_polynomials


FIRST_SURVIVORS = {3: 114328, 5: 113940, 7: 114604, 9: 114023, 11: 114452, 13: 114248}


@cache
def root_multipliers(m):
    """Tables for multiplication by the powers of a primitive m-th root."""
    d = next(i for i in range(1, m) if pow(2, i, m) == 1)
    order = (1 << d) - 1
    modulus = field_polynomials()[d]
    powers = []
    value = 1
    for _ in range(order):
        powers.append(value)
        value <<= 1
        if value > order:
            value ^= modulus
    if value != 1 or len(set(powers)) != order:
        raise ArithmeticError('the coefficient field generator has the wrong order')
    return [{0: 0, **{v: powers[(j+k*order//m) % order] for j, v in enumerate(powers)}}
            for k in range(m)]


@cache
def norm_monomials(m, residues):
    """Coefficient-one monomials in prod_j(sum_i Z_i zeta^(j*residues_i))."""
    multipliers = root_multipliers(m)
    width = m.bit_length()
    terms = {0: 1}
    for j in range(m):
        new = {}
        for i, residue in enumerate(residues):
            scale = multipliers[(j*residue) % m]
            increment = 1 << (width*i)
            for key, coeff in terms.items():
                new[key+increment] = new.get(key+increment, 0) ^ scale[coeff]
        terms = {key: c for key, c in new.items() if c}
    if set(terms.values()) != {1}:
        raise ArithmeticError('the formal norm does not have binary coefficients')
    return np.array([[(key >> (width*i)) % (1 << width) for i in range(5)]
                     for key in terms], dtype=np.int32).T


def power_polynomials(m, taps):
    # prod_j f(zeta^j T) = f_m(T^m) for roots r^m of f_m. The leading
    # coefficient is one because m is odd. Repeated exponents cancel at evaluation.
    exponents = np.vstack([np.zeros_like(taps[0]), taps, np.full_like(taps[0], DEGREE)]).T
    permutation = np.argsort(exponents % m, axis=1, kind='stable')
    exponents = np.take_along_axis(exponents, permutation, axis=1)
    residues = exponents % m
    keys = residues @ np.array([m**j for j in range(5)], dtype=np.int64)
    indices = np.argsort(keys)
    groups = []
    for group in np.split(indices, np.flatnonzero(np.diff(keys[indices]))+1):
        terms = norm_monomials(m, tuple(map(int, residues[group[0]])))
        sums = exponents[group] @ terms
        if np.any(sums % m):
            raise ArithmeticError('formal norm exponent is not divisible by m')
        groups.append((group, (sums//m).astype(np.int16)))
    result = np.full((len(keys), max(values.shape[1] for _, values in groups)), DEGREE+1, dtype=np.int16)
    for group, values in groups:
        result[group, :values.shape[1]] = values
    return result


class PowerFibers(SplitFibers):
    def __init__(self, taps, control, bits, modulus, terms):
        super().__init__(taps, control, bits, modulus)
        self.terms = terms

    def evaluations(self, point, indices=None):
        powers = self.powers[self.logs[point]*np.arange(DEGREE+1) % self.order]
        powers = np.append(powers, np.uint16(0))  # padding in the norm matrix
        include_control = indices is None or indices[-1] == len(self.terms)
        rows = self.terms if indices is None else self.terms[indices[:-1] if include_control else indices]
        values = np.bitwise_xor.reduce(powers[rows], axis=1)
        if include_control:
            values = np.append(values, np.bitwise_xor.reduce(powers[self.control_terms]))
        if np.any(values == 0):
            raise ArithmeticError('a degree-1229 modulus has an auxiliary-field root')
        return self.logs[values]


def check_power(m, taps, control):
    terms = power_polynomials(m, taps)
    x = polynomial(2)
    n = len(taps[0])
    for i in np.linspace(0, n-1, 37, dtype=int):
        f = polynomial((1 << DEGREE) + 1 + sum(1 << int(j) for j in taps[:,i]))
        mask = 0
        for j in terms[i]:
            if j <= DEGREE:
                mask ^= 1 << int(j)
        if not polynomial(mask).compose_mod(x.pow_mod(m, f), f).is_zero():
            raise ArithmeticError('power-polynomial substitution failed')
    first = PowerFibers(taps, control, 12, 0x1053, terms)
    second = PowerFibers(taps, control, 16, 0x1100b, terms)
    tested, survivors = 0, 0
    pairs = []
    for u in range(1,64):
        for v in range(1,64):
            if (u,v) == (2,1) or not (u|v) & 0b101010 or polynomial(u).gcd(polynomial(v)) != 1:
                continue
            tested += 1
            indices = first.survivors(u,v)
            survivors += len(indices)
            if len(indices):
                pairs.extend((int(i),u,v) for i in second.survivors(u,v,indices))
    first.full_column.cache_clear()
    if (tested, survivors, pairs) != (2015, FIRST_SURVIVORS[m], [(n,37,10)]):
        raise ArithmeticError(f'unexpected candidates at m={m}: {tested}, {survivors}, {pairs}')
    f = polynomial(control)
    if x.pow_mod(1 << 1219, f)*polynomial(10) % f != polynomial(37):
        raise ArithmeticError('the dense positive control failed the original Frobenius equation')
    print(f'm={m}, {tested} maps, {survivors} first-field survivors, only the verified dense control remains.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--power', type=int, choices=FIRST_SURVIVORS, action='append',
                        help='replay just the indicated power (may repeat)')
    args = parser.parse_args()
    taps = support_table()
    control = int(json.loads(CONTROL.read_text())['modulus_hex'], 16)
    for m in args.power or FIRST_SURVIVORS:
        check_power(m, taps, control)
