"""Check the seventh root, translated dilations, and optional degree-262146 powers.

The default requires python-flint. For the extended checks compile the two C++
backends as shown in their headers and supply --powers PATH --factors PATH.
"""

import argparse
from math import gcd, prod
from pathlib import Path
from subprocess import check_output

from flint import fmpz, nmod_poly

from check_cubic_components import check_translated_dilations

N = 262146
G = 2**N-1
X = nmod_poly([0, 1], 2)
WITNESS = Path(__file__).resolve().parents[1]/'data'/'degree-262146-elliptic-seventh.bin'
PRIMES = (3, 7, 87383, 262147, 349529, 1398113, 5242921, 13893739,
          217334762761, 320522506303, 4690767254460090160943, 1787363373488812416764791)
WEIGHTS = (131365, 131265, 131435, 130807, 130895, 130553, 131187)


def poly(mask):
    return nmod_poly([int(bit) for bit in bin(mask)[2:][::-1]], 2)


def seventh():
    assert N == 2*3*43691 and fmpz(43691).is_prime() and fmpz(N+1).is_prime()
    assert all(pow(2, N//p, N+1) != 1 for p in (2, 3, 43691))
    assert G % 7 == 0 and G % 49 != 0
    data = WITNESS.read_bytes()
    assert len(data) == (N+7)//8
    v = int.from_bytes(data, 'little')
    assert v.bit_length() <= N
    assert poly(v).pow_mod(7, X**N+X**3+1) == X+1
    print('Degree 262146: verified the seventh root by direct multiplication.')
    return v


def quintic_classes():
    covered = set()
    for d, s, mask in (
        (3, 2, 0xd), (5, 3, 0x3d), (7, 5, 0x9d), (14, 2, 0x699d),
        (20, 1, 0x100021), (40, 7, 0x10840000021),
        (168, 39, 0x122629d4edb597600d4ce0f4c691314c5d817a575ad),
    ):
        f = poly(mask)
        period = d//gcd(d, 4)
        assert f.degree() == d and f.factor()[1] == [(f, 1)] and 210 % period == 0
        assert (X.pow_mod(2**(4*s)+4, f)+X**5+1) % f == 0
        assert d < 2**(4*(s if s > 1 else s+period))+4
        covered.update(range(s, 210, period))
    assert len(covered) == 162
    print('Quintic dilations: 162 residue classes modulo 210 excluded for s > 1.')


def classify():
    check_translated_dilations()
    # Check just the new exponents above the previous cutoff.
    handled = []
    for h in range(18, 30):
        if h % 2:
            n = 2**h+4
            m = n//3
            if h % 6 == 3:
                assert gcd(m-1, pow(2, m, m-1)-1) % 3 == 0
            else:
                # Reciprocal of the translated trinomial.
                divisor = poly({1: 0x49, 5: 0xb}[h % 6])
                assert (X.pow_mod(n, divisor)+X**3+1) % divisor == 0
            handled.append(n)
        else:
            n = 2**h+2
            if h == 18:
                assert n == N  # handled by seventh()
            elif h % 6 == 4:
                m = n//3
                assert gcd(m, pow(2, m, m)-1) % 3 == 0
            else:
                assert not fmpz(n+1).is_prime()
            handled.append(n)
        if h % 4 == 0:
            n = 2**h+4
            divisor = poly({20: 0xd, 24: 0x100021, 28: 0x10840000021}[h])
            assert (X.pow_mod(n, divisor)+X**5+1) % divisor == 0
            handled.append(n)
    assert len(set(handled)) == 15
    print('Through 2^30+1 only degree 4098 remains open for proper translated dilations.')


def powers(backend, t, jobs):
    payload = ''.join(f'{a} {e:b}\n' for a, e in jobs).encode()
    rows = check_output([backend, str(t)], input=payload).splitlines()
    assert len(rows) == len(jobs)
    return [int(row, 16) for row in rows]


def projections(backend, v):
    for t in (6, 8, 12):
        n = 2**t+2
        f = X**n+X**3+1
        jobs = [(a, (2**n-1)//p) for a in (1, 5, 32) for p in (1, 3, 7, 11)]
        for (a, e), value in zip(jobs, powers(backend, t, jobs)):
            assert poly(value) == (X**a+1).pow_mod(e, f)
    assert all(fmpz(p).is_prime() and G % p == 0 for p in PRIMES)
    q = 2**43691
    cofs = []
    for c in (q-1, q+1, q*q+q+1, q*q-q+1):
        for p in PRIMES:
            while c % p == 0:
                c //= p
        assert gcd(c, prod(cofs)) == 1 and c > 1
        cofs.append(c)
    known = 3*prod(PRIMES)
    assert known*prod(cofs) == G and gcd(known, prod(cofs)) == 1
    jobs = [(1, G//p) for p in PRIMES]
    jobs += [(1, G//c) for c in cofs]
    jobs += [(1, G), (1, pow(7, -1, G//7)), (5, G//7)]
    results = powers(backend, 18, jobs)
    assert all(0 < y < 2**N for y in results)
    assert [p for p, y in zip(PRIMES, results) if y == 1] == [7]
    assert all(y != 1 for y in results[len(PRIMES):-3])
    full, root, w = results[-3:]
    assert (full, root) == (1, v)
    assert w != 1 and poly(w).pow_mod(7, X**N+X**3+1) == 1
    print('Twelve prime tests, four residual components and both auxiliary powers verified.')
    return w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--powers', type=Path)
    parser.add_argument('--factors', type=Path)
    args = parser.parse_args()
    if args.factors and not args.powers:
        parser.error('--factors requires --powers')
    v = seventh()
    classify()
    quintic_classes()
    if args.powers:
        w = projections(args.powers.resolve(), v)
        if args.factors:
            data = WITNESS.read_bytes()+w.to_bytes((N+7)//8, 'little')
            rows = check_output([args.factors.resolve()], input=data).splitlines()
            assert tuple(map(int, rows)) == WEIGHTS
            print('Weights of the seven factors:', WEIGHTS)


if __name__ == '__main__':
    main()
