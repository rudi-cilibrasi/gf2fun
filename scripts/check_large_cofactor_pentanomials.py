"""Verify binary pentanomial orders with published Mersenne cofactor primes.

Requires python-flint. Optionally pass --certificates DIR with each original
https://factordb.com/cert/ID saved as DEGREE.cert.gz (gzip the HTTP body).
This checks the links and sizes in the original certificates. The primality
of the largest factor in each row uses the cited published ECPP result.
"""
import argparse
import gzip
import json
import subprocess
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path

from flint import fmpz

from check_prime_cofactor_five_term_orders import read_records, require, trinomial_divisor, x_power

TABLE = Path(__file__).resolve().parents[1]/'data'/'large-cofactor-pentanomials.json'


def audit(path, value, record):
    digest = sha256()
    count = 0
    candidate = False
    header = False
    with gzip.open(path,'rb') as src:
        for name,fields in read_records(src,digest):
            if name == 'PRIMO - Primality Certificate':
                require(not header and int(fields['Format'])==4 and
                        int(fields['TestCount'])==record['count'], 'wrong PRIMO header')
                header = True
            elif name == 'Candidate':
                require(header and not candidate and int(fields['N'].replace('$','0x'),0)==value,
                        'wrong candidate')
                candidate = True
            elif name.isdecimal():
                count += 1
                require(candidate and int(name)==count, 'wrong chain order')
                step = {k:int(x.replace('$','0x'),0) for k,x in fields.items()}
                require(set(step) in ({'S','W','J','T'}, {'S','W','A','B','T'}, {'S','B'}, {'S','Q'})
                        and step['S']>0, 'unexpected step type')
                # Elliptic steps use N+1-W, Lucas N+1, Pocklington N-1.
                w = step.get('W',0 if 'Q' in step else 2)
                child,r = divmod(value+1-w,step['S'])
                require(r==0 and child>1 and (isqrt(child)-1)**4>value,'invalid child')
                if 'W' not in step:
                    require((child-1)**2>value,'short Lucas or Pocklington step')
                value = child
    require(count==record['count'] and digest.hexdigest()==record['digest'] and
            value==record['terminal'] and fmpz(value).is_prime(), 'incorrect certificate or terminal prime')
    print(f'Checked {count} links and terminal prime {value}.',flush=True)


def powers(n,taps,order,primes,backend):
    if not backend:
        for p in primes:
            yield x_power(n,taps,order//p)
        return
    # NTL obtains the final prime by exact division of the group order.
    request = ' '.join(map(str,[n,*taps,len(primes),*primes[:-1]]))+'\n'
    raw = subprocess.check_output([backend.resolve()],input=request.encode('ascii'))
    width = (n+7)//8
    require(len(raw)==width*len(primes),'incorrect power count')
    for offset in range(0,len(raw),width):
        yield int.from_bytes(raw[offset:offset+width],'little')


def check(n,record,directory,backend):
    taps = record['taps']
    require(len(taps)==3 and 0<taps[0]<taps[1]<taps[2]<n and fmpz(n).is_prime(), 'invalid support or degree')
    if n%8 in (3,5):
        require(trinomial_divisor(n,record['trinomial_divisor']), 'trinomial exception survives')
    order = (1<<n)-1
    factors = record['factors']
    large,r = divmod(order,prod(factors))
    require(not r and large>max(factors) and all(p>1 and fmpz(p).is_prime() for p in factors),
            'incorrect factorization')
    require(sha256(large.to_bytes((large.bit_length()+7)//8,'big')).hexdigest()==record['prime_sha256'],
            'changed published cofactor')
    if directory:
        audit(directory/f'{n}.cert.gz',large,record)
    primes = [1,*factors,large]
    for p,(weight,digest),x in zip(primes,record['powers'],powers(n,taps,order,primes,backend),strict=True):
        require((x==1)==(p==1) and x.bit_count()==weight and
                sha256(x.to_bytes((n+7)//8,'little')).hexdigest()==digest, 'incorrect order power')
    print(f'Degree {n} with taps {taps} passed the full power and {len(factors)+1} prime-index tests.',flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates',type=Path)
    parser.add_argument('--degree',type=int)
    parser.add_argument('--backend',type=Path,help='use the adjacent C++ NTL implementation')
    args = parser.parse_args()
    table = json.loads(TABLE.read_text())
    for degree in ([args.degree] if args.degree else map(int,table)):
        check(degree,table[str(degree)],args.certificates,args.backend)
