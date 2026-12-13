"""Count retained cubic lines and prove rank bounds with exact arithmetic.

Use --published for the rank arithmetic alone. The full census requires
python-flint, NumPy, SymPy, and a C++17 compiler with OpenMP.
"""
import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

Q = 1024
RECORD = Path(__file__).resolve().parents[1]/"data"/"degree-1229-cubic-secants.txt.gz"

ANCHORS = 160
N = Q**2
CUBICS = (Q**3-Q)//3


def generate(anchors=ANCHORS):
    from check_1229_seroussi_large_places import read_model, packed
    _, field, sc, _, _ = read_model()
    ring = field.context()
    x = ring.gen()
    u = sc[6]
    h = x*x+x+sc[246]
    for i in range(anchors):
        z = sc[i]
        w = u/(z*z+z+sc[246])
        assert w != z
        U = (x+z)*(x+w)
        D = (x*h+u)*(x+z)
        V = (u+h*z)*(u+h*w)
        for j in range(Q+1):
            if j<Q and sc[j] in (z,w):
                continue
            L = x+sc[j] if j<Q else ring.one()
            T = u+h*sc[j] if j<Q else h
            f = [U,U*x,L]
            pull = [V*h,u*V,T*h*h]
            row = [i,j]
            basis = []
            for a,b in [(1,2),(2,0),(0,1)]:
                p,r = divmod(f[a]*pull[b]+f[b]*pull[a],D)
                assert r.is_zero() and p.degree()<=5
                basis.append(p)
                mask = packed(p)
                row.extend((mask>>(10*k))%Q for k in range(6))
            if j==Q and i%16==0:
                m,n = sc[37],sc[812]
                F,J = U+m*L,U*x+n*L
                product = F
                for a in sc:
                    product = product*(J+a*F) % field
                compact = D*(m*basis[0]+n*basis[1]+basis[2])
                assert (compact.pow_mod(Q,field)-h.pow_mod(3*Q,field)*product)%field == 0
            yield ' '.join(map(str,row))+'\n'


def prove(raw):
    assert sha256(raw).hexdigest() == 'c291f53282464137f14eb71a1e1b3a8fd7da870af63961dfcda2f61f33d76c57'
    counts = [[] for _ in range(ANCHORS)]
    for line in raw.splitlines():
        i,j,r = map(int,line.split())
        assert 0<=i<ANCHORS and 0<=j<=Q and 0<=r<=N
        counts[i].append(r)
    assert all(len(row)==Q-1 for row in counts)
    R = sum(map(sum,counts))
    H = sum(r*r for row in counts for r in row)
    W = R-Fraction(H,N)
    # Compare each partition with its own average column weight.
    delta = Fraction(R,Q*(Q-1))
    V = ANCHORS*(Q*W+H-Fraction(sum(sum(row)**2 for row in counts),Q-1))
    # Across all retained lines, count ordered pairs sharing a row.
    B = Fraction(Q*349867*(N-349867),N)*ANCHORS*(Q-1)
    off = 342**2*R + 684*(isqrt(int(B*W))+1) + B
    rank = CUBICS-int((V+off)/delta**2)
    assert 683**50 < 2**471
    modular = rank-(471*rank)//6800
    free = CUBICS-rank+(471*rank+94199)//94200
    print('digest',sha256(raw).hexdigest())
    print('lines, squared counts',R,H)
    print('squared partition totals',sum(sum(row)**2 for row in counts))
    print('range',min(map(min,counts)),max(map(max,counts)))
    print('diagonal, off-diagonal losses',float(V/delta**2),float(off/delta**2))
    print('rational rank, prime rank, exponent bound',rank,modular,free)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--published', action='store_true')
    args = parser.parse_args()
    raw = gzip.decompress(RECORD.read_bytes())
    if not args.published:
        from check_degree_1229 import COFACTOR
        assert COFACTOR > 2**942
        with TemporaryDirectory() as tmp:
            exe = Path(tmp)/'secants'
            run(['g++','-std=c++17','-O3','-march=native','-fopenmp',
                 Path(__file__).with_suffix('.cpp'),'-o',exe],check=True)
            assert check_output([exe],input=''.join(generate()).encode()) == raw
    prove(raw)
