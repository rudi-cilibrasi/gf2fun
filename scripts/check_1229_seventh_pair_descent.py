"""Verify both linked sparse roots through the same binary place quotient.

Build check_1229_seventh_pair_descent.cpp with C++17, -O3, NTL and GMP.
Pass its executable as the positional argument. --first expands only the two
degree-640 places. The default also multiplies all 2,117,682 terminal places.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_height_two_norm_pairs import require
from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA, polynomial


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('backend',type=Path)
    ap.add_argument('--first',action='store_true')
    args = ap.parse_args()
    record = json.loads(gzip.decompress((DATA/'degree-1229-seventh-pair-descent.json.gz').read_bytes()))
    taps = [[166,249,332],[332,726,1089]]
    require(record['taps']==taps and record['anchor']=='W0','incorrect linked pair or numerical anchor')
    roots = json.loads((DATA/'degree-1229-additional-three-prime-logarithms.json').read_text())['roots']
    left,right = [int(next(r for r in roots if r['taps']==s)['root_hex'],16) for s in taps]
    modulus = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    anchor, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
               if r['name']=='W0']
    field = polynomial(modulus)
    require(gcd(7,GROUP)==1 and all(polynomial(left).pow_mod(GROUP//p,field)!=1 for p in PRIMES),
            'incorrect unit power or primary test on the linked roots')
    require(record['first_lines']==[69,5] and len(record['second_lines'])==2058 and
            min(record['second_lines'])==1 and max(record['second_lines'])==453,'invalid line indices')
    values = [modulus,left,right,int(anchor['power_basis_hex'],16),int(record['numerator'],16),
              int(record['denominator'],16),*record['first_lines']]
    if not args.first:
        values.extend(record['second_lines'])
    command = [args.backend.resolve()] + (['--first'] if args.first else [])
    subprocess.run(command,input='\n'.join(map(str,values))+'\n',text=True,check=True)


if __name__=='__main__':
    main()
