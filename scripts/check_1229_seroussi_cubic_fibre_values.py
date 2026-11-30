"""Verify the 241 actual quartics of the Seroussi cubic against original-field powers.

Run with CPython 3.11, NumPy and python-flint 0.9.0.
Build the NTL backend from scripts/check_1229_height_two_norm_bank.cpp with
-lntl. The default combines both small-prime logarithms using CRT. Supply
--cofactor FILE with an SCF2 receipt to test a cofactor logarithm per quartic.
"""
import argparse
from collections import Counter
import gzip
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

from check_1229_height_two import CERTIFICATE, binary_polynomial
from check_1229_height_two_norm_pairs import require
from check_1229_hermitian_descent import K, Q, bits, element, matrix, pencil
from check_1229_seroussi_sextic_descent import RECEIPT, conjugate
from check_1229_seroussi_sextic_quartics import BANK, packed_cofactor
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial

PRIMARY = DATA/'degree-1229-seroussi-cubic-fibre-primary.bin.gz'


def check(backend,primary,cofactor):
    data = gzip.decompress(primary.read_bytes())
    require(data[:8]==struct.pack('<4sI',b'SCF1',241) and len(data)==8+241*164,
            'wrong primary-component receipt')
    models = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    model, = [r for r in models['models'] if (r['u'],r['v'])==(6,246)]
    theta = element(models['constant_generator_in_quadratic_extension'])
    restrict = {bits(binary_polynomial(i,K)(theta)):i for i in range(Q)}
    primary_row = json.loads(RECEIPT.read_text())['cubic']
    h = matrix([element(c) for c in primary_row['hermitian']])
    multiplicities = Counter()
    for member in pencil(h):
        for f,m in member.factor()[1]:
            if f.degree()==2:
                mask = sum(restrict[bits(c)]<<(10*i) for i,c in enumerate(f*conjugate(f)))
                multiplicities[mask] += m
    require(len(multiplicities)==241 and set(multiplicities.values())=={2}, 'wrong primary source')
    if cofactor:
        extra = gzip.decompress(cofactor.read_bytes())
        require(extra[:8]==struct.pack('<4sI',b'SCF2',241) and len(extra)==8+241*118,
                'wrong cofactor-log receipt')
    first,second = PRIMES[:2]
    modulus = COFACTOR if cofactor else first*second
    rows = []
    small_sum = [0,0]
    inv = pow(first,-1,second)
    for j in range(241):
        pos = 8+164*j
        mask = int.from_bytes(data[pos:pos+6],'little')
        coord = int.from_bytes(data[pos+6:pos+160],'little')
        e,f = struct.unpack_from('<HH',data,pos+160)
        require(0<=e<first and 0<=f<second, 'noncanonical primary exponent')
        small_sum[0]+=e
        small_sum[1]+=f
        combined = e+first*((f-e)*inv%second)
        if cofactor:
            combined = int.from_bytes(extra[8+118*j:8+118*(j+1)],'little')
            require(combined<COFACTOR,'noncanonical cofactor logarithm')
        rows.append((mask,coord,combined))
    require({r[0] for r in rows}==set(multiplicities) and len({r[1] for r in rows})==241
            and [small_sum[0]%first,small_sum[1]%second]==[19850,7469], 'wrong quartic bank')
    binary = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    w0, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
           if r['name']=='W0']
    header = [int(model['binary_modulus_hex'],16),binary,int(model['constant_generator_hex'],16),
              int(model['certified_generator_hex'],16),int(w0['power_basis_hex'],16),modulus,*PRIMES,len(rows)]
    source = '\n'.join(' '.join(map(str,r)) for r in [header,*rows])+'\n'
    subprocess.run([backend.resolve()],input=source,text=True,check=True)
    # Recover both known sides from the actual binary-coordinate field elements.
    field = polynomial(binary)
    target_value = polynomial(int(primary_row['target_coordinate'],16))
    product = polynomial(1)
    for mask,coordinate,_ in rows:
        product = product*polynomial(coordinate)%field
    offset_value = target_value.pow_mod(2*Q,field)*product.pow_mod(GROUP-2,field)%field
    record = json.loads((DATA/'degree-1229-seroussi-cubic-fibre-system.json').read_text())
    offset = int(record['cofactor_offset'])
    with gzip.open(BANK,'rt') as stream:
        quartics = json.load(stream)
    ordered = sorted(int(r[1],16) for groups in quartics.values() for _,records in groups for r in records)
    available = dict(zip(ordered,packed_cofactor(DATA/'degree-1229-seroussi-sextic-cofactor.bin.gz'),strict=True))
    shared, = [(m,c) for m,c,_ in rows if m in available]
    base = polynomial(int(w0['power_basis_hex'],16)).pow_mod(GROUP//COFACTOR,field)
    reduced_value = offset_value*polynomial(shared[1]).pow_mod(2,field)%field
    reduced_log = (offset+2*available[shared[0]])%COFACTOR
    for value,log in [(offset_value,offset),(reduced_value,reduced_log)]:
        require(gcd(log,COFACTOR)==1 and value.pow_mod(GROUP//COFACTOR,field)==base.pow_mod(log,field)
                and all(value.pow_mod(GROUP//p,field)!=1 for p in PRIMES), 'nonprimitive cubic offset')
    print('Both original-field offsets have full primitive order, before and after absorbing the one known quartic.')
    print(f'Independently reconstructed 241 prescribed quartics; {sum(gcd(r[2],modulus)==1 for r in rows)} unit exponents.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',type=Path,required=True)
    parser.add_argument('--primary',type=Path,default=PRIMARY)
    parser.add_argument('--cofactor',type=Path)
    args = parser.parse_args()
    check(args.backend,args.primary,args.cofactor)
