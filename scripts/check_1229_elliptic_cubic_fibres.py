"""Check cubic Frobenius classes, norm lifts and sparse weights over the degree-1229 census."""
import argparse
import csv
import gzip
import io
import subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_degree_1229 import N
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

MINIMUM = {
    (0,0):(263,1,[(658,1221,1225)]), (0,1):(397,1,[(2,4,1101)]),
    (0,2):(263,1,[(130,1037,1101)]), (1,0):(57,1,[(1160,1217,1226)]),
    (1,1):(335,1,[(71,77,1226)]), (1,2):(303,2,[(393,1223,1228),(898,1223,1228)]),
}


def substitution(translate, mode):
    x, one = polynomial(2), polynomial(1)
    a,b=((x,one),(x+1,one),(x,x+1))[mode]
    denominator=a*b*b
    numerator=a**3+(1-translate)*denominator+b**3
    return numerator,denominator


def weight_scan(translate, mode, targets):
    numerator,denominator=substitution(translate,mode)
    term=denominator**N
    terms=[]
    for e in range(N+1):
        terms.append(mask_of(term))
        if e<N:
            term=term//denominator*numerator
    base=terms[0]^terms[N]
    best=3*N+2
    witnesses=[]
    for a,b,c in targets:
        f=base^terms[a]^terms[b]^terms[c]
        require(f.bit_length()==3*N+1 and f&1, "not a monic unit-constant lift")
        w=f.bit_count()
        if w<best:
            best=w
            witnesses=[]
        if w==best:
            witnesses.append((a,b,c))
    expected,number,points=MINIMUM[translate,mode]
    require((best,len(witnesses),sorted(witnesses))==(expected,number,points),"minimum differs")
    for taps in witnesses:
        # Build each record directly by homogeneous substitution.
        f=polynomial(0)
        for e in (0,*taps,N):
            f+=numerator**e*denominator**(N-e)
        require(f.degree()==3*N and irreducible(f) and mask_of(f).bit_count()==best,
                "record polynomial fails direct verification")
    print(f"translate={translate} map={mode}: minimum weight {best}, attained {number} time(s).")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="compiled check_1229_elliptic_cubic_fibres.cpp")
    parser.add_argument("--weights",action="store_true",help="replay all six rational-image weight minima")
    args=parser.parse_args()
    raw=gzip.decompress(SUPPORTS.read_bytes())
    require(sha256(raw).hexdigest()==SUPPORT_DIGEST,"wrong input supports")
    signed=gzip.decompress((DATA/"degree-1229-elliptic-norm-components.bin.gz").read_bytes())
    require(sha256(signed).hexdigest()=="794627e4f2a001db2a73c60388b2710c5b498f9b1c8c0c7c0b35193c73203a04",
            "wrong signed norm classes")
    classes=[2*(b>>2)+int(bool(b&3)) for b in signed]
    if args.backend:
        scan=subprocess.run([str(args.backend.resolve())],input=raw,stdout=subprocess.PIPE,check=True)
        expected=[i+4*j for i,j in zip(classes[::2],classes[1::2],strict=True)]
        require(list(map(int,scan.stdout.split()))==expected,"cubic recurrence differs from norm classes")
    count=Counter(classes)
    require(count=={0:211934,1:424320,2:957,3:1955},"incorrect cubic splitting histogram")
    targets=[[],[]]
    for i,row in enumerate(csv.DictReader(io.StringIO(raw.decode()))):
        direct=tuple(int(row[k]) for k in "abc")
        reciprocal=tuple(N-j for j in reversed(direct))
        for j,taps in enumerate((direct,reciprocal)):
            flag=classes[2*i+j]
            trace=((N-1 in taps) and (N-2 not in taps)) ^ (N-3 in taps)
            require(flag//2==int(trace),"incorrect translate from Newton sums")
            if flag%2:
                targets[trace].append(taps)
    print("426,275 irreducible lifts of degree 3,687, and 212,891 split cubic fibres.")
    if args.weights:
        for translate in (0,1):
            for mode in range(3):
                weight_scan(translate,mode,targets[translate])


if __name__=="__main__":
    main()
