"""Check every three-tap support through width 85 in degree 66981, plus the listed orders."""

import argparse
from itertools import combinations
import json
from math import comb, gcd, prod
from pathlib import Path
import sys

from check_factor_base import modulus, polynomial
from check_low_tap_frobenius import cuda_packages
from period_coordinate import mask_of


N = 66981
LIMIT = 85
TABLE = Path(__file__).resolve().parents[1] / "data" / "degree-66981-orders.json"
EXCEPTION = (27, 28, 58)
X = polynomial(2)


def sieve(n=N, limit=LIMIT):
    rows = list(combinations(range(1, limit+1), 3))
    for degree in range(2, 9):
        leading = 1 << degree
        for divisor in range(leading+1, 2*leading, 2):
            fixed = mask_of(X.pow_mod(n, polynomial(divisor))) ^ 1
            powers = [1]
            for _ in range(limit):
                value = powers[-1] << 1
                powers.append(value ^ divisor if value & leading else value)
            rows = [(a, b, c) for a, b, c in rows if powers[a]^powers[b]^powers[c] != fixed]
    return rows


def flint_powers(n, rows, initial, steps, exponents=None):
    result = []
    for i, (taps, value) in enumerate(zip(rows, initial, strict=True)):
        f = modulus(n, taps)
        residue = polynomial(value).pow_mod(1 << steps, f) if value != 1 else polynomial(1)
        if exponents is not None:
            residue = (residue*X.pow_mod(exponents[i], f)) % f
        result.append(mask_of(residue))
    return result


class CudaPowers:
    def __init__(self):
        self.cp, self.np = cuda_packages()
        source = Path(__file__).with_name("low_tap_frobenius.cu").read_text()
        source += Path(__file__).with_name("degree_66981_frobenius.cu").read_text()
        self.kernel = self.cp.RawKernel(source, "run_powers")
        self.kernel.compile()

    def __call__(self, n, rows, initial, steps, exponents=None):
        cp, np = self.cp, self.np
        words = (n+31)//32
        stride = words+3
        data = b"".join(value.to_bytes(4*stride, 'little') for value in initial)
        values = cp.asarray(np.frombuffer(data, dtype='<u4'))
        taps = cp.asarray(rows, dtype=cp.int32)
        width = steps if exponents is not None else 0
        digits = (''.join(format(e, f'0{steps}b') for e in exponents).encode()
                  if width else b'0')
        bits = cp.asarray(np.frombuffer(digits, dtype=np.uint8)-ord('0'))
        for offset in range(0, steps, 256):
            parameters = map(np.int32, (width, offset, n, words, min(256, steps-offset)))
            self.kernel((len(rows),), (256,), (values, taps, bits, *parameters), shared_mem=8*stride)
        return [int.from_bytes(v.tobytes(), 'little') for v in values.get().reshape(-1, stride)]


def check(powers):
    sys.set_int_max_str_digits(0)
    row = json.loads(TABLE.read_text())[str(N)]
    order = (1 << N)-1
    factors = row['order_factors']
    if prod(factors) != order or len(set(factors)) != 14 or factors[0] != 7:
        raise ValueError('incorrect field-order factor list')
    largest = factors[-1]
    known = order//largest
    degrees = (3, 83, 269)
    proper = [(1 << (N//q))-1 for q in degrees]
    if (gcd(known, largest) != 1 or any(gcd(largest, v) != 1 for v in proper)
            or known*(2*N+1) <= 1 << 23092):
        raise ValueError('the lower bound on root orders failed')
    if order*prod((1 << q)-1 for q in degrees) != prod(proper)*157923222309031*largest:
        raise ValueError('the recorded cyclotomic factor does not match')
    full = [tuple(row['taps']), *map(tuple, row['additional_taps'])]
    expected = {taps for taps in full if taps[-1] <= LIMIT} | {EXCEPTION}
    if len(expected) != 6 or min(c for a, b, c in expected) != 56:
        raise ValueError('incorrect short-support list')

    # Exercise both the optional exponent bits and the fold with a partial final word.
    sample = [(3, 9, 19), (2, 7, 27), (1, 12, 31)]
    start = [1 << 61, (1 << 62)+5, 12345]
    extra = [(1 << 300)-5, 0, (1 << 150)+9]
    if powers(63, sample, start, 300, extra) != flint_powers(63, sample, start, 300, extra):
        raise ArithmeticError('small-degree FLINT comparison failed')

    rows = sieve()
    print(f'{len(rows)} of {comb(LIMIT, 3)} supports pass the degree-eight sieve.', flush=True)
    fixed = set()
    for first in range(0, len(rows), 512):
        batch = rows[first:first+512]
        residues = powers(N, batch, [2]*len(batch), N)
        fixed.update(taps for taps, value in zip(batch, residues, strict=True) if value == 2)
    if fixed != expected:
        raise ArithmeticError(f'unexpected full Frobenius fixed points: {fixed ^ expected}')

    supports = [*full, EXCEPTION]
    residues = [2]*len(supports)
    previous = 0
    for q in (269, 83, 3):
        exponent = N//q
        residues = powers(N, supports, residues, exponent-previous)
        previous = exponent
        for taps, value in zip(supports, residues, strict=True):
            if modulus(N, taps).gcd(polynomial(value^2)) != 1:
                raise ArithmeticError(f'Rabin gcd failed for {taps} at {q}')
    if any(value != 2 for value in powers(N, supports, residues, N-previous)):
        raise ArithmeticError('full Frobenius test failed on a recorded support')

    exponents = [order, *(order//q for q in factors)]
    for taps in supports:
        residues = powers(N, [taps]*len(exponents), [1]*len(exponents), N, exponents)
        missed = [q for q, value in zip(factors, residues[1:], strict=True) if value == 1]
        if residues[0] != 1 or missed != ([7] if taps == EXCEPTION else []):
            raise ArithmeticError(f'order powers failed for {taps}')
        print(f'{taps} passed Rabin. Factors giving an index power of one: {missed}', flush=True)
    print('Exactly six irreducibles have all three taps at most 85. The least possible width is 56.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', action='store_true', help='use FLINT for the full census instead of CUDA')
    args = parser.parse_args()
    check(flint_powers if args.cpu else CudaPowers())
