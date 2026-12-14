"""Verify the simultaneous quartic block at degree 1229.

Supply the compiled coverage and block executables and the bulk, quartic,
paired and coverage replay directories, in that order. See the compiler
commands at the tops of the two C++ files. Use a little-endian host.
"""
import argparse
import gzip
import subprocess
import tempfile
from pathlib import Path

from check_1229_q256_biquadratic import B, T, RING, H, L
from check_1229_q256_bulk import check_digest
from check_1229_q256_quartic import CORRECTION, MODULUS, binary_norm, polynomial, DATA

CERT = DATA/'degree-1229-q256-block.bin.gz'


def support(h, p, n, cubic):
    """Reconstruct one equation directly in the degree-1229 field."""
    u = RING([B[x] for x in p.to_bytes(4, 'little')]+[B[1]])
    v = RING([B[n & 255], B[n >> 8], B[int(not cubic)], B[int(cubic)]])
    if binary_norm(u, RING) != polynomial(2**32+h):
        raise ArithmeticError('target norm')
    source, rem = divmod(u**256*v+v**256*u, T**256+T)
    if rem != RING.zero():
        raise ArithmeticError('source division')

    def substitute(f):
        return sum((f[i]*H**i*L**(4-i) for i in range(f.degree()+1)), RING.zero())

    compact, rem = divmod(u*substitute(v)+v*substitute(u), T*L+H)
    if rem != RING.zero() or compact.degree() != 20+cubic:
        raise ArithmeticError('compact division')
    d = binary_norm(compact, RING)
    if d.pow_mod(256, MODULUS) != CORRECTION*binary_norm(source, RING) % MODULUS:
        raise ArithmeticError('field identity')

    def mask(f):
        return sum(int(x) << i for i, x in enumerate(f)) % 2**32

    result = set()
    for f, _ in d.factor()[1]:
        if 32 % f.degree() and 24 % f.degree():
            raise ArithmeticError('unsupported compact factor')
        if f.degree() == 32:
            result.add(mask(f))
    for k in B:
        f = u+v*k
        if f.is_irreducible():
            result.add(mask(binary_norm(f, RING)))
    return result


def check_samples(samples, table):
    cases = []
    for line in samples.read_text().splitlines():
        degree, h, p, n, *ids = map(int, line.split())
        cases.append((support(h, p, n, degree == 21), set(ids)))
    if len(cases) != 32:
        raise ArithmeticError('sample count')
    wanted = set.union(*(s for s, _ in cases))
    indices = {}
    with table.open() as stream:
        for i, line in enumerate(stream):
            h = int(line.split(' ', 1)[0])
            if h in wanted:
                indices[h] = i
    for s, ids in cases:
        if {indices[h] for h in s if h in indices} != ids:
            raise ArithmeticError('projected support')
    print('Verified 32 sample identities and projected supports')


def run(args, path):
    inputs = [args.paired/'equations', args.coverage/'extra', args.bulk/'equations',
              args.quartic/'joint']
    for file, digest in zip(inputs, (
            '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374',
            '29f5c23f7c2cbc44299b44e18211a434c85910d0f638c678676d17cde643e73e',
            '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2',
            'b201bece2822db3c16651da1e56258b77cc947549de80ea0caecaeb429555c35'), strict=True):
        check_digest(file, digest)
    table, projected = path/'block', path/'projected'
    subprocess.run([args.scan.resolve(), *inputs, path/'missing', projected, path/'pivots', table],
                   check=True)
    check_digest(projected, '7a88c4a789c28b8b4bea4506bdb293058c9afbba702209b89e95a701c50e948f')
    check_digest(table, 'd82671b8991ebfd78609efc8f272b745872b38592f7a56c564f6dd4dbc03ca89')
    codes, samples = path/'codes', path/'samples'
    check_digest(CERT, '33077767acaf8d5d5b7a6fd5ec12552e9f5da24d51bea3ed7abca39f012c7542')
    codes.write_bytes(gzip.decompress(CERT.read_bytes()))
    output = subprocess.check_output([args.block.resolve(), table, projected, codes, samples],
                                     text=True)
    q, c, pivots = map(int, output.split())
    if (q, c, pivots) != (5762575, 371866, 6461648):
        raise ArithmeticError('block counts')
    check_samples(samples, table)
    print('Verified', q, 'quadratic and', c, 'cubic pencils')
    print('Total pivots', 27816962+pivots, 'remaining', 134215680-27816962-pivots)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'block', 'bulk', 'quartic', 'paired', 'coverage'):
        parser.add_argument(name, type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args(), Path(tmp))
