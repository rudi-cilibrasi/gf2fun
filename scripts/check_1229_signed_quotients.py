"""Check projected sparse-root orders against signed binary quotient exponents.

Build the C++17 backend with NTL, GMP and OpenMP. Run this driver with
numpy, python-flint and sympy. --binomials checks the two-digit denominators.
With no range option it checks all denominators with at most three digits.
Use --reverse with check_1229_reverse_signed_quotients.cpp to place these
three-digit expressions in the numerator.
"""
import argparse
import json
import subprocess
import tempfile
from math import gcd
from pathlib import Path

from check_1229_partner_differences import check_digest
from check_1229_sparse_frobenius import support_table
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N
from check_factor_base import DATA, polynomial


def check_witness():
    record = json.loads((DATA/'degree-1229-quotient-primitive.json').read_text())
    certificate = 'degree-1229-q1024-certificate.json'
    if record['field_certificate'] != certificate:
        raise ArithmeticError('unexpected generator certificate')
    field_record = json.loads((DATA/certificate).read_text())
    field = polynomial(int(field_record['modulus_hex'],16))
    num, den = (int(record[key],16) for key in ('numerator','denominator'))
    if record['degree'] != N or gcd(num*den,GROUP) != 1:
        raise ArithmeticError('the recorded exponent does not preserve full order')
    mask = int(record['minimal_polynomial_hex'],16)
    root = polynomial(2).pow_mod(num*pow(den,-1,GROUP) % GROUP,field)
    if (mask.bit_length() != N+1 or mask.bit_count() != record['weight']
            or polynomial(mask).compose_mod(root,field) != 0):
        raise ArithmeticError('incorrect primitive polynomial')
    print(f"Verified the explicit primitive polynomial with {mask.bit_count()} terms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path, nargs='?')
    parser.add_argument('--witness', action='store_true',
                        help='verify the explicit primitive polynomial only')
    parser.add_argument('--cache', type=Path, help='keep or reuse the sparse trace table')
    parser.add_argument('--reverse', action='store_true',
                        help='use the reverse backend and three-digit numerators')
    parser.add_argument('--four-digits', action='store_true',
                        help='use the four-digit signed-sum projection backend')
    limits = parser.add_mutually_exclusive_group()
    limits.add_argument('--binomials', action='store_true')
    limits.add_argument('--interval', nargs=2, type=int, metavar=('START', 'STOP'))
    args = parser.parse_args()
    if args.witness:
        check_witness()
        return
    if args.backend is None:
        parser.error('the quotient census requires a backend')
    if args.four_digits and (args.reverse or args.binomials or args.interval):
        parser.error('--four-digits runs the complete signed-sum search')
    if args.reverse and args.binomials:
        parser.error('the two-binomial scan uses the forward backend')
    limit = 1227 if args.reverse or args.binomials else 1000827
    first, stop = args.interval or (0, limit)
    if not 0 <= first < stop <= limit:
        parser.error('invalid denominator index range')
    model, = (r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==1024)
    field = int(model['modulus_hex'],16)
    certificate = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    if field != int(certificate['modulus_hex'],16):
        raise ArithmeticError('incorrect primitive-generator coordinate')
    supports = support_table().T
    with tempfile.TemporaryDirectory() as session, tempfile.TemporaryFile(mode='w+') as source:
        cache = args.cache or Path(session)/'sparse-traces.bin'
        print(KNOWN, COFACTOR, field, int(model['sparse_root_hex']['seroussi'],16),
              len(supports), file=source)
        for a,b,c in supports:
            print(a,b,c,file=source)
        def run(mode, path, *indices):
            source.seek(0)
            subprocess.run([args.backend.resolve(),mode,path,*map(str,indices)],stdin=source,check=True)
        if not cache.exists():
            with tempfile.TemporaryDirectory(dir=cache.parent) as staging:
                pending = Path(staging)/'rows.bin'
                run('build',pending)
                check_digest(pending)
                pending.replace(cache)
        check_digest(cache)
        if args.four_digits:
            run('control', cache)
            run('scan', cache)
            return
        if args.reverse:
            run('reverse-control',cache,98,99)
            run('reverse',cache,first,stop)
        else:
            run('control',cache,9420,9421)
            run('scan',cache,first,stop)


if __name__ == '__main__':
    main()
