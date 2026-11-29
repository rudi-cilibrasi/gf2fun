"""Find every normalized low-height power identity whose cleared equation is a pentanomial."""
import csv
import gzip
import hashlib
import io
from math import gcd

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_degree_1229 import GROUP, N
from check_factor_base import modulus, polynomial
from make_witnesses import mask_product

HEIGHT = 10


def supports():
    raw = gzip.decompress(SUPPORTS.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == SUPPORT_DIGEST
    masks = set()
    for row in csv.DictReader(io.StringIO(raw.decode())):
        taps = tuple(int(row[k]) for k in ('a', 'b', 'c'))
        for triple in (taps, tuple(N-e for e in reversed(taps))):
            masks.add((1 << N) | 1 | sum(1 << e for e in triple))
    assert len(masks) == 639166
    return masks


def main():
    sparse = supports()
    # powers[e] contains all A with positive degree and deg(A^e) < N.
    powers = [[] for _ in range(N+1)]
    for base in range(3, 2 << HEIGHT, 2):
        d = base.bit_length()-1
        value = 1
        for exponent in range(1, (N-1)//d+1):
            value = mask_product(value, base)
            powers[exponent].append((base, value.bit_count(), value))
    found = set()
    for exponent, varied in enumerate(powers[1:], start=1):
        # A^e and B^e have the same parity as A and B. Only opposite
        # parities can give a pentanomial, regardless of overlaps.
        choices = [(1, 1, 1), *varied]
        by_parity = ([entry for entry in choices if entry[1]%2 == 0],
                     [entry for entry in choices if entry[1]%2 == 1])
        for b, weight_b, denominator in choices:
            shift = N+1-denominator.bit_length()
            high = denominator << shift
            for a, weight_a, numerator in by_parity[1-(weight_b%2)]:
                if abs(weight_a-weight_b) > 5:
                    continue
                candidate = high ^ numerator
                if candidate.bit_count() != 5 or candidate not in sparse:
                    continue
                taps = tuple(i for i in range(1, N) if (candidate >> i) & 1)
                found.add((taps, shift, exponent, a, b))
    # If deg(A^e)=N, primality of N and HEIGHT<N require A=T+1 and e=N.
    # Then B=1 and one monomial cannot reduce these 64 terms to five.
    assert N.bit_count() == 6
    expected = {((5,6,1221), 1221, 1, 97, 257),
                ((8,1223,1224), 1223, 1, 257, 67)}
    if found != expected:
        raise ArithmeticError(f'unexpected compact power equations: {found}')
    for taps, s, e, a, b in found:
        field = modulus(N, taps)
        assert gcd(s*e, GROUP) == 1
        left = polynomial(2).pow_mod(s, field)*polynomial(b).pow_mod(e, field) % field
        assert left == polynomial(a).pow_mod(e, field)
    print('Height eight is minimal. Through ten the two reciprocal supports give all identities.')


if __name__ == '__main__':
    main()
