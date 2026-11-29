"""Reconstruct the exact elliptic orders of all 639,166 oriented sparse abscissae.

Compile the adjacent C++17 source with -O3 -march=native -fopenmp -lntl -lgmp
and pass --backend PATH to recompute every non-three component. --gp [PATH]
independently checks affine point orders, planted failures, and the four primes.
The default reconstructs the full signed census from the two compact archives.
"""
import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter
from math import prod
import os
from pathlib import Path
import subprocess

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_factor_base import DATA

N = 1229
Q = (1 << N) + 1
RECEIPT = DATA / 'degree-1229-elliptic-abscissa-orders.json.gz'
THREE = DATA / 'degree-1229-elliptic-norm-components.bin.gz'
NAMED = {(2,6,15), (27,50,77), (77,646,861), (166,249,332), (332,726,1089), (136,683,819)}


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pari_replay(gp, samples, primes):
    # Check arbitrary affine point operations using the opposite-branch
    # invariant order. Half-trace supplies a reproducible ordinate.
    tests = []
    for taps, shift, mask in samples:
        a,b,c = taps
        tests.append(f'checkone({a},{b},{c},{int(shift)},{mask});')
    program = f"""
n={N};Q=2^n+1;ps={primes};
checkone(a,b,c,shift,mask)={{
  my(f=Mod(1,2)*(x^n+x^c+x^b+x^a+1),r=ffgen(f,'r),u=r+shift,v=u^3,t=v);
  for(i=1,(n-1)/2,t=t^4+v);
  if(t^2+t!=v,error("bad half trace"));
  my(E=ellinit([0,0,1,0,0],r),P=[u,t]);
  if(ellmul(E,P,Q)!=[0],error("wrong group order"));
  for(i=1,4,
    if((ellmul(E,P,Q/ps[i])!=[0])!=bittest(mask,i-1),error("affine component mismatch")));
  if(mask==15,
    for(i=1,4,
      my(R=ellmul(E,P,ps[i]));
      if(R==[0] || ellmul(E,R,Q/ps[i])!=[0],error("failed planted elliptic control"))));
}};
    """
    body = 'if(vecmin(apply(isprime,ps))!=1,error("composite group-order factor"));'
    program += 'audit()={' + body + ''.join(tests) + 'print("verified")};\n'
    program += 'iferr(audit(),err,print(err);quit(1));\n'
    run = subprocess.run([gp, '-qf', '-s', '128M'], input=program, text=True,
                         capture_output=True, check=True)
    check(run.stdout.splitlines() == ['verified'] and not run.stderr, 'PARI affine audit failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--backend', type=Path, help='recompute every projected Kummer abscissa')
    group.add_argument('--outcomes', type=Path, help='compare an existing one-byte-per-input native output')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--gp', nargs='?', const='gp', help='also use PARI for independent point and prime proofs')
    args = parser.parse_args()
    check(args.jobs > 0, 'need a positive thread count')
    with gzip.open(RECEIPT,'rt') as stream:
        receipt=json.load(stream)
    support=gzip.decompress(SUPPORTS.read_bytes())
    three=gzip.decompress(THREE.read_bytes())
    check(digest(support)==SUPPORT_DIGEST and digest(three)==receipt['three_sha256'],
          'support or signed three-component archive differs')
    size=len(three)
    check(size==639166, 'incomplete oriented census')
    masks=bytearray([7])*size
    previous=-1
    for j,value in receipt['exceptions']:
        check(previous<j<size and 0<=value<7, 'invalid exception record')
        masks[j]=value
        previous=j
    check(digest(masks)==receipt['component_sha256'], 'wrong signed-component support')
    primes=json.loads((DATA/'degree-2458-projective-orders.json').read_text())['relative_primes']
    check(primes[:2]==[3,2459] and len(set(primes))==4 and prod(primes)==Q,
          'incorrect factorization of the group order')
    rows=csv.DictReader(io.StringIO(support.decode('ascii')))
    indices=Counter()
    orientations=[Counter(),Counter()]
    pairs=Counter()
    samples=[]
    payload=bytearray()
    audit_exceptions={j for j,_ in receipt['exceptions'][:4]}
    for i,row in enumerate(rows):
        t=tuple(int(row[k]) for k in 'abc')
        pair=[]
        for side,taps in enumerate((t,tuple(N-e for e in reversed(t)))):
            j=2*i+side
            shift=(N-1 in taps and N-2 not in taps) ^ (N-3 in taps)
            check(three[j] in (0,1,2,4,5,6) and bool(three[j]&4)==shift, 'wrong affine branch')
            combined=2*masks[j]+int(bool(three[j]&3))
            index=prod(p for k,p in enumerate(primes) if not combined&(1<<k))
            indices[index]+=1
            orientations[side][index]+=1
            pair.append(index)
            if taps in NAMED or j in audit_exceptions:
                samples.append((taps,shift,combined))
            if args.backend:
                payload.extend(('%d %d %d\n'%taps).encode('ascii'))
        pairs[tuple(pair)]+=1
    check(2*(i+1)==size and {t for t,_,_ in samples}>=NAMED, 'incomplete support scan')
    check(dict(sorted(indices.items()))=={int(k):v for k,v in receipt['indices'].items()},
          'index census differs')
    check([sorted(c.items()) for c in orientations]==
          [[tuple(row) for row in side] for side in receipt['orientations']], 'orientation census differs')
    check(sorted([*key,v] for key,v in pairs.items())==receipt['paired_indices'], 'reciprocal census differs')
    if args.backend:
        run=subprocess.run([args.backend.resolve()],input=payload,capture_output=True,check=True,
                           env={**os.environ,'OMP_NUM_THREADS':str(args.jobs)})
        check(run.stdout==masks, 'native elliptic components differ')
    if args.outcomes:
        check(args.outcomes.read_bytes()==masks,'saved elliptic components differ')
    if args.gp:
        pari_replay(args.gp,samples,primes)
        print('PARI verified all four primes, the named orders, genuine exceptions and planted failures.')
    print(f'{size:,} oriented pentanomials. Elliptic order Q/index counts {sorted(indices.items())}.')


if __name__=='__main__':
    main()
