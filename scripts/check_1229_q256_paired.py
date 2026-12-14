"""Reconstruct the paired quadratic equations and their triangular pivots.

Pass the three executables built from check_1229_q256_paired.cpp (GFNI),
check_1229_q256_paired_ntl.cpp and check_1229_q256_peel.cpp, followed by
the output directories of check_1229_q256_bulk.py --forest and the full
check_1229_q256_quartic.py replay. Use --output to retain equations and
pivots. The peel executable needs about 6 GiB RAM.
"""
import argparse
import struct
import subprocess
import tempfile
from pathlib import Path

from check_1229_q256_biquadratic import B, T, RING, H, L, CORRECTION
from check_1229_q256_bulk import DIGESTS, check_digest
from check_1229_q256_cubic_cover import binary_norm
from check_1229_q256_hermitian import MODULUS, polynomial

COUNT = 14671596
X = polynomial(2)


def sample(row):
    """Check an original-field identity and reconstruct both quartic lists."""
    code, *compact = row
    a, b, c, d = (B[j] for j in code.to_bytes(4, 'big'))
    infinity = code >> 24 == 255
    if b == B[0] or d == c*c:
        raise ArithmeticError('degenerate parameter')

    def form(y, z, denominator):
        if infinity:
            u = y**2+y*(B[1]/b)
            v = z**2+z*denominator*(B[1]/b)
            return denominator**2*d+(v+denominator**2*u)*c+u*v
        u, v = y+a, z+denominator*a
        r, s = u+b, (v+denominator*b)*denominator
        return r*s*d+(r*v**2+s*u**2)*c+(u*v)**2

    # Radix 17 separates the two exponents through eight norm factors.
    packed = binary_norm(form(T**17, T, RING.one()), RING)
    source = polynomial(sum(int(x) << (256*(k//17)+k%17) for k, x in enumerate(packed)))
    norm = binary_norm(form(T, H, L), RING)
    if norm.pow_mod(256, MODULUS) != CORRECTION*source % MODULUS:
        raise ArithmeticError('incorrect identity')
    for low in compact:
        if low:
            norm, rem = divmod(norm, polynomial((1 << 32) | low))
            if rem:
                raise ArithmeticError('compact mask')
    if any(16 % r.degree() and 24 % r.degree() for r, _ in norm.factor()[1]):
        raise ArithmeticError('unexpected compact factor')

    y = T+a
    for t in B:
        if not int((b*t).trace()):
            continue
        if infinity:
            norms = [b*c*t+b**2*d]
        elif d != B[0]:
            norms = [(1+c*t)/d]
        else:
            norms = B if c*t == B[1] else ()
        for n in norms:
            if not int((n/t**2).trace()):
                continue
            if infinity:
                f = T**4*b**2+T**2*(1+b*t)+T*t+n
            else:
                f = y**4*n+y**3*t+y**2*(1+b*t)+b**2
            source, rem = divmod(source, binary_norm(f, RING))
            if rem:
                raise ArithmeticError('source mask')
    if any(16 % r.degree() for r, _ in source.factor()[1]):
        raise ArithmeticError('unexpected source factor')


def samples(equations):
    with equations.open('rb') as stream:
        for i in range(32):
            stream.seek(16*((COUNT-1)*i//31))
            sample(struct.unpack('<4I', stream.read(16)))
    print('Verified 32 sample identities and source factorizations', flush=True)


def run(args, path):
    for name in ('product.txt', 'seroussi.txt'):
        check_digest(args.bulk/name, DIGESTS[name])
    cubic = args.bulk/'equations'
    joint = args.quartic/'joint'
    check_digest(cubic, '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    check_digest(joint, 'b201bece2822db3c16651da1e56258b77cc947549de80ea0caecaeb429555c35')
    equations, pivots = path/'equations', path/'pivots'
    subprocess.run([args.scan.resolve(), equations], check=True)
    check_digest(equations, '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374')
    subprocess.run([args.ntl.resolve(), equations], check=True)
    samples(equations)
    report = subprocess.check_output([args.peel.resolve(), equations, cubic, joint,
                                      args.bulk/'product.txt', args.bulk/'seroussi.txt', pivots],
                                     text=True)
    print(report, end='', flush=True)
    if report.splitlines()[:3] != [
            'available 126658423',
            'edges 966519589 new 107553783 targets 14789378 14823523 27572282 queue 1365747',
            'pivots 14671596 targets 6751939 6764342 11476107']:
        raise ArithmeticError('unexpected elimination results')
    check_digest(pivots, '7383b678a8228309fdd0f697e492fe7a7e4e9f9cf5f42a95f65b04cae0838901')
    print('Total unit pivots', 13145366+COUNT)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'ntl', 'peel', 'bulk', 'quartic', '--output'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
