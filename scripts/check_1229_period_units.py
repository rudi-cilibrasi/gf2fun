"""Enumerate all odd cyclotomic trace polynomials of degree below 1229.

Build check_1229_period_units.cpp with NTL, GMP and OpenMP, then pass its
path to this script. Binary coefficient masks use the constant bit first.
"""
import argparse
import subprocess
from math import gcd, prod
from pathlib import Path

from check_degree_1229 import check_known_order
from check_factor_base import polynomial
from period_coordinate import frobenius_indices, mask_of, period_polynomial

N = 1229
P = 2*N+1
G = (1 << N)-1


def odd_primes(limit):
    primes = []
    for candidate in range(3, limit+1, 2):
        if all(candidate % p for p in primes if p*p <= candidate):
            primes.append(candidate)
    return primes


def conductors():
    """Grow odd prime powers while keeping the totient at most 2(n-1)."""
    bound = 2*(N-1)
    primes = odd_primes(bound+1)

    def extend(start, t, phi, factors):
        if factors:
            yield t, phi//2, factors
        for index in range(start, len(primes)):
            p = primes[index]
            size = phi*(p-1)
            if size > bound:
                break
            multiple = t*p
            while size <= bound:
                yield from extend(index+1, multiple, size, factors+(p,))
                size *= p
                multiple *= p

    return sorted(extend(0, 1, 1, ()))


def trace_units(rows):
    """Extract U_t from D_t/T by dividing out all proper nontrivial divisors."""
    roots = {}
    previous, current = 0, 2
    wanted = {t for t, _, _ in rows}
    for t in range(1, max(wanted)+1):
        if t in wanted:
            # D_t(T)/T is a square in characteristic two.
            root = sum(((current >> (2*j+1)) & 1) << j for j in range((t+1)//2))
            for d, divisor in roots.items():
                if t % d == 0:
                    root = exact_quotient(root, divisor)
            roots[t] = root
        previous, current = current, (current << 1) ^ previous
    return roots


def exact_quotient(dividend, divisor):
    quotient = 0
    while dividend.bit_length() >= divisor.bit_length():
        shift = dividend.bit_length()-divisor.bit_length()
        quotient ^= 1 << shift
        dividend ^= divisor << shift
    if dividend:
        raise ArithmeticError('inexact trace-polynomial division')
    return quotient


def check(backend, pairs):
    rows = conductors()
    if len(rows) != 1593 or rows[-1][0] != 5775:
        raise ArithmeticError('incorrect totient sieve')
    masks = trace_units(rows)
    if len(set(masks.values())) != len(rows):
        raise ArithmeticError('duplicate cyclotomic trace')
    indices = frobenius_indices(N)
    modulus = period_polynomial(N)
    check_known_order(modulus)
    payload = [str(mask_of(modulus))]
    for t, degree, factors in rows:
        frobenius = 1 << indices[(t//prod(factors)) % P]
        exponent = frobenius * prod((1 << indices[p])-1 for p in factors) * pow(2, -1, G) % G
        if gcd(exponent, G) != 1 or masks[t].bit_length() != degree+1:
            raise ArithmeticError(f'bad degree or nonunit exponent at conductor {t}')
        payload.append(f'{t} {exponent} {masks[t]}')
    run = subprocess.run([backend.resolve()], input='\n'.join(payload)+'\n',
                         text=True, capture_output=True, check=True)
    outputs = [int(line) for line in run.stdout.splitlines()]
    if len(outputs) != len(rows) or any(f.bit_length() != N+1 for f in outputs):
        raise ArithmeticError('incomplete minimal-polynomial census')
    if len(set(outputs)) != 1230:
        raise ArithmeticError('incorrect number of distinct Frobenius orbits')
    weights = [f.bit_count() for f in outputs]
    least = min(weights)
    minimizers = [(r[0], f) for r, f, w in zip(rows, outputs, weights) if w == least]
    if least != 109 or [t for t, _ in minimizers] != [983]:
        raise ArithmeticError('incorrect least weight')
    witness = polynomial(minimizers[0][1])
    if witness.compose_mod(polynomial(masks[983]), modulus) != 0:
        raise ArithmeticError('extremal polynomial failed independent evaluation')
    print('The 1593 trace units have 1230 distinct minimal polynomials of degree 1229.')
    print('The unique least weight is 109 at conductor 983. The root has the order of the Gauss period.')
    # The Frobenius-difference pair (j,k)=(2,1) gives a cubed.
    # For the cubic image, eliminate T in F_2[Y][T]/(T^3-Y).
    # The norm of A+B*T+C*T^2 is A^3+Y*B^3+Y^2*C^3+Y*A*B*C.
    y = polynomial(2)
    pieces = [polynomial(sum(int(modulus[i]) << (i//3) for i in range(j, N+1, 3)))
              for j in range(3)]
    a, b, c = pieces
    cube_minimal = a**3+y*b**3+(y**2)*c**3+y*a*b*c
    if (cube_minimal.degree() != N or mask_of(cube_minimal).bit_count() != 85
            or cube_minimal.compose_mod(y**3, modulus) != 0):
        raise ArithmeticError('incorrect 85-term polynomial of the cubed period')
    if pairs:
        run = subprocess.run([backend.resolve(), '--pairs'], input=f'{mask_of(modulus)}\n',
                             text=True, capture_output=True, check=True)
        if run.stdout.split() != ['188805', '85', '376996', '85']:
            raise ArithmeticError('incorrect Frobenius-difference pair sweep')
        print('Both pair searches have minimum weight 85, attained by the cubed period.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--pairs', action='store_true', help='also replay all 565801 difference pairs')
    args = parser.parse_args()
    check(args.backend, args.pairs)
