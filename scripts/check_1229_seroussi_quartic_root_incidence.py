"""Reconstruct the quartic-root circle of each incident signed Seroussi place.

The default replays all 9,339 candidate quartics with python-flint 0.9.0. For
the complete independent determinant scan, compile the companion C++17 source
with -O3 -fopenmp and pass --backend BINARY --frontier FILE, where FILE comes
from check_1229_seroussi_cubic_relation_forest.py --export-terms. --work-dir
exports incidences.tsv and frontier-circles.json in canonical order. --lookup
tests a single degree-6, 8 or 12 prime without the frontier. --affine-octics
checks the entire par-factors.jsonl export from the affine line verifier. The JSON
rows are [quartic mask, signed weight, circle coefficients, compact factors].
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import unpack
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_real_compact_catalogue import Q, base_field, bits, digest, packed
from check_factor_base import DATA

ARCHIVE = DATA/'degree-1229-seroussi-quartic-root-frontier.json.gz'
FRONTIER_SHA = 'f66f21b367afadddd59f62eb04488876e0b0b50c2b4d938323b889997971c878'
CANDIDATE_SHA = 'a3305bc682b80a17ad959eb23bbbb88152d24ae04639b67f0bf5eba640a9a4d0'
ARCHIVE_SHA = '6cc263e35e881fb4d4e9b72018c5fb421625590657227521381ad47e131c8ac9'
DEGENERATE = [(1135184902147,1024),(1792170022701,1024),(1941722172741,1024),
              (2002011064268,1024),(2097422958662,1024),(2100538870337,1048576),
              (2162104224630,1024)]


def canonical(row):
    lead = next(v for v in row if v != 0)
    return tuple(v/lead for v in row)


def determinant(r,s,t):
    return (r[0]*(s[1]*t[2]+s[2]*t[1])+r[1]*(s[0]*t[2]+s[2]*t[0])
            +r[2]*(s[0]*t[1]+s[1]*t[0]))


def deck_check(ring,sc):
    f,g,*_ = circle_basis(ring,sc)
    a = f[2]*g[0]+g[2]*f[0]
    b = f[1]*g[0]+g[1]*f[0]
    d = f[2]*g[1]+g[2]*f[1]
    lam = (b/d)**(Q//2)
    sig = a/d+lam
    require((bits(lam),bits(sig))==(284,189),'pencil deck coordinate')
    def deck(n,d):
        return (lam+sig)*n+lam**2*d,n+(lam+sig)*d
    def rational(n,d):
        return sc[6]*d**2,n**2+n*d+sc[246]*d**2
    x,one = ring.gen(),ring.one()
    m,n = rational(*deck(x,one))
    a,b = deck(*rational(x,one))
    commutator = m*b+a*n
    factors = sorted(packed(p) for p,e in commutator.factor()[1] for _ in range(e))
    require(commutator.degree()==4 and factors==[0x7ba,0x7ce,0x13ef1d],
            'projective commutation locus')
    m,n = rational(lam,sc[1])
    require(m!=lam*n,'common fixed pole')


class QuarticGeometry:
    """Cross ratios, semilinear projectivities and coefficient norms over B."""
    def __init__(self):
        self.ring,self.sc = base_field()
        deck_check(self.ring,self.sc)
        field = fq_default_ctx(modulus=binary_polynomial(0x10000a5b12b,fmpz_mod_poly_ctx(2)),
                               var='t')
        self.field,self.polys = field,fq_default_poly_ctx(field)
        def smallest_root(poly):
            return min((z for z,_ in self.polys(poly).roots()),key=bits)
        theta = smallest_root([1,0,0,1,0,0,0,0,0,0,1])
        self.base = [field.zero()]
        for j in range(10):
            self.base.extend([v+theta**j for v in self.base])
        kappa = self.base[next(j for j,c in enumerate(self.sc) if c.trace()!=0)]
        omega = smallest_root([kappa,1,1])
        self.tau = smallest_root([kappa*omega,1,1])
        require(omega.frobenius(10)==omega+1 and self.tau.frobenius(20)==self.tau+1,
                'quadratic tower')
        self.pivots = {}
        basis = (field.one(),omega,self.tau,self.tau*omega)
        for i,factor in enumerate(basis):
            for j in range(10):
                value = bits(self.base[1<<j]*factor)
                coordinate = 1<<(10*i+j)
                while value.bit_length() in self.pivots:
                    pivot,code = self.pivots[value.bit_length()]
                    value ^= pivot
                    coordinate ^= code
                require(value!=0,'dependent tower basis')
                self.pivots[value.bit_length()] = (value,coordinate)
        x = self.polys.gen()
        h = x*x+x+self.base[246]
        lam,sig = self.base[284],self.base[189]
        self.den_u = self.base[6]+lam*h
        self.den_v = x+lam
        self.num_u,self.num_v = sig*h,sig

    def encode(self,value):
        v,c = bits(value),0
        while v:
            pivot,code = self.pivots[v.bit_length()]
            v ^= pivot
            c ^= code
        return c

    def incidence(self,mask):
        """Return the canonically oriented Hermitian form and its compact factors, or None."""
        poly = self.polys([self.base[(mask>>(10*j))&(Q-1)] for j in range(5)])
        roots = poly.roots()
        require(len(roots)==4,'quartic splitting or separability')
        z = min((z for z,_ in roots),key=bits)
        require(len({bits(z.frobenius(10*j)) for j in range(4)})==4,'quartic degree')
        u = self.num_u(z)/self.den_u(z)
        v = self.num_v/self.den_v(z)
        def norm(w):
            v = w*w.frobenius(20)
            return v*v.frobenius(10)
        require(norm(u+1+v.frobenius(10))==norm(u.frobenius(10)+v),
                'native determinant disagrees with field norm')
        points = []
        for j in range(4):
            points.append((u,v))
            u,v = 1+v.frobenius(10),u.frobenius(10)
        if any(len({bits(p[j]) for p in points})!=4 for j in (0,1)):
            return None
        equations = [[a,self.field.one(),a*b,b] for a,b in points[:3]]
        matrix = canonical([determinant(*(row[:i]+row[i+1:] for row in equations))
                            for i in range(4)])
        a,b,c,d = matrix
        require(a*d!=b*c and all(a*x+b==(c*x+d)*y for x,y in points),'projectivity')
        require(self.descends(matrix),'semilinear descent of projectivity')
        return self.compact_row(matrix,mask)

    def descends(self,matrix):
        a,b,c,d = matrix
        if a*d==b*c:
            return False
        aq,bq,cq,dq = [v.frobenius(10) for v in matrix]
        return canonical((aq*a+bq*c,aq*b+bq*d,cq*a+dq*c,cq*b+dq*d))==(
            self.field.one(),self.field.one(),self.field.zero(),self.field.one())

    def lookup(self,mask):
        """For an irreducible degree-6, 8 or 12 B-mask, return (circle, factors) or None.

        'factors' includes multiplicity in the degree-four coefficient norm.
        The circle uses the same tower basis as Pencil.circle_log.
        """
        poly = unpack(mask,self.ring,self.sc)
        require(poly.degree() in (6,8,12) and poly.is_monic() and poly.is_irreducible(),
                'lookup requires a monic irreducible degree-6, 8 or 12 B-mask')
        lifted = unpack(mask,self.polys,self.base)
        factors = lifted.factor()[1]
        if poly.degree()==8:
            require(len(factors)==4 and all(p.degree()==2 and e==1 for p,e in factors),
                    'incorrect octic splitting')
            return self.octic_row(factors[0][0],mask)
        require(len(factors)==poly.degree()//3 and all(p.degree()==3 and e==1 for p,e in factors),
                'incorrect relative cubic splitting')
        cubic = factors[0][0]
        # Write the cubic as A*K*h + B*K + C*h + D by triangular elimination.
        # The degrees of K*h, h, K, 1 are 3, 2, 1, 0.
        x = self.polys.gen()
        h = x*x+x+self.base[246]
        lam,sig,num = self.base[284],self.num_v,self.base[6]
        K = self.den_v
        A = cubic[3]
        rem = cubic-A*K*h
        C = rem[2]
        rem -= C*h
        B = rem[1]
        D = (rem-B*K)[0]
        b,d = B/num,D/(num*sig)
        a,c = (A+lam*b)/sig,(C+sig*lam*d)/(sig*sig)
        require(cubic==self.num_v*(c*self.num_u+d*self.den_u)+K*(a*self.num_u+b*self.den_u),
                'cubic basis interpolation')
        matrix = canonical((a,b,c,d))
        if not self.descends(matrix):
            return None
        require((c==0 and a==d)==(poly.degree()==6),'exceptional translation degree')
        return self.compact_row(matrix,mask)

    def octic_row(self,factor,mask):
        # Work at a single octic root in the quadratic residue field of L[X].
        u = (self.num_u*self.den_u.inverse_mod(factor))%factor
        v = (self.num_v*self.den_v.inverse_mod(factor))%factor
        equations = []
        for _ in range(3):
            equations.append([u,self.polys.one(),(u*v)%factor,v])
            u,v = 1+v.pow_mod(Q,factor),u.pow_mod(Q,factor)
        minors = [determinant(*(r[:i]+r[i+1:] for r in equations))%factor for i in range(4)]
        lead = next((v for v in minors if not v.is_zero()),None)
        if lead is None:
            return None
        inverse = lead.inverse_mod(factor)
        coefficients = [(v*inverse)%factor for v in minors]
        # An admissible matrix is projectively fixed by q^4.
        if any(v.degree()>0 for v in coefficients):
            return None
        matrix = [v[0] for v in coefficients]
        if not self.descends(matrix):
            return None
        return self.compact_row(matrix,mask)

    def compact_row(self,matrix,mask):
        orientations = [tuple(v.frobenius(10*j) for v in matrix) for j in range(4)]
        a,b,c,d = min(orientations,key=lambda m:tuple(self.encode(v) for v in m))
        tau,tauq = self.tau,self.tau.frobenius(10)
        form = canonical((c,c*tauq+a,c*tau+d,(c*tau+d)*tauq+a*tau+b))
        A,B,G,D = form
        conjugate = canonical((A.frobenius(10),G.frobenius(10),B.frobenius(10),D.frobenius(10)))
        require(form==conjugate and A*D!=B*G,'nonsingular Hermitian source')
        parameters = [self.encode(v) for v in form]
        require(max(parameters)<Q**2,'circle coefficients outside the quadratic field')
        compact = self.num_v*(c*self.num_u+d*self.den_u)+self.den_v*(a*self.num_u+b*self.den_u)
        norm_poly = self.polys.one()
        for j in range(4):
            norm_poly *= self.polys([v.frobenius(10*j) for v in compact])
        coeffs = [self.encode(v) for v in norm_poly.monic()]
        require(max(coeffs)<Q,'coefficient norm outside the base')
        factors = self.ring([self.sc[k] for k in coeffs]).factor()[1]
        masks = sorted(packed(p) for p,e in factors for _ in range(e))
        require(mask in masks,'signed place missing from compact')
        return parameters,masks


def init_worker():
    global geometry
    geometry = QuarticGeometry()


def check_chunk(chunk):
    out = []
    for mask,weight in chunk:
        result = geometry.incidence(mask)
        if result is not None:
            out.append([mask,weight,*result])
    return out


def check_octic_chunk(chunk):
    for parameters,factors in chunk:
        actual = geometry.lookup(factors[-1])
        require(actual is not None and actual[1]==factors,'octic lookup compact')
        if parameters is None:
            require(actual[0][0]==0,'octic on an affine line')
        else:
            require(actual[0]==parameters,'signed octic circle')
    return len(chunk)


def check_octics(pool,rows):
    chunks = (rows[i:i+128] for i in range(0,len(rows),128))
    return sum(pool.map(check_octic_chunk,chunks))


def verify(work,jobs,frontier=None,backend=None,affine_octics=None):
    work.mkdir(parents=True,exist_ok=True)
    model = QuarticGeometry()
    affine = 2266823063907231014400483155804930386
    sextic = 2158179713173148181
    require(model.lookup(affine)==([0,1,602113,453632],[affine])
            and model.lookup(2266823063907231014400483155804930410) is None
            and model.lookup(sextic)==([0,1,1,105],[sextic,sextic]),'degree-12 and degree-6 controls')
    require(model.lookup(1303087615089279493672528)==
            ([0,1,602113,0],[1351862357552,1303087615089279493672528])
            and model.lookup(2409440029265427247715879)==
            ([1,81385,81318,249],[1099874079909,2409440029265427247715879])
            and model.lookup(1303087615089279493672529) is None,
            'affine and signed octic controls')
    hits = work/'incidences.tsv'
    if frontier:
        require(digest(frontier)==FRONTIER_SHA,'signed forest input')
        subprocess.run([backend.resolve(),frontier,hits],check=True)
    else:
        raw = gzip.decompress(ARCHIVE.read_bytes())
        require(sha256(raw).hexdigest()==ARCHIVE_SHA,'archived geometry')
        rows = sorted([(r[0],r[1]) for r in json.loads(raw)]+DEGENERATE)
        hits.write_text(''.join(f'{mask} {weight}\n' for mask,weight in rows))
    require(digest(hits)==CANDIDATE_SHA,'candidate masks or signed weights')
    rows = [tuple(map(int,line.split())) for line in hits.read_text().splitlines()]
    require(len(rows)==9339 and jobs>0,'candidate count or number of workers')
    with ProcessPoolExecutor(jobs,initializer=init_worker) as pool:
        chunks = (rows[i:i+128] for i in range(0,len(rows),128))
        output = [r for chunk in pool.map(check_chunk,chunks) for r in chunk]
        signed = [(r[2],r[3]) for r in output if r[3][-1]>>80==1]
        require(check_octics(pool,signed)==4732,'signed octic comparisons')
        print('All 4732 signed octic lookups agree in circle parameters and factors',flush=True)
        if affine_octics:
            receipt = json.loads((DATA/'degree-1229-seroussi-quartic-root-lines.json').read_text())
            require(digest(affine_octics)==receipt['factors_sha256'],'affine circle factors')
            with affine_octics.open() as stream:
                affine = [(None,factors) for _,factors in map(json.loads,stream)
                          if factors[-1]>>80==1]
            signed_set = {tuple(factors) for _,factors in signed}
            affine_set = {tuple(factors) for _,factors in affine}
            require(len(signed_set&affine_set)==6 and
                    len({f[-1] for f in signed_set|affine_set})==len(signed_set|affine_set)==135421,
                    'affine and signed octic overlap or inconsistent companion quartic')
            require(check_octics(pool,affine)==130695,'affine octic comparisons')
            print('130695 affine octic lookups agree with their catalogue compacts')
    profiles = Counter(tuple((p.bit_length()-1)//10 for p in r[3]) for r in output)
    require(profiles=={(4,8):4732,(4,4,4):4600},'compact factor profiles')
    require(len({tuple(r[2]) for r in output})==len(output)==9332,'circle count')
    require(sum(r[2][0]==0 for r in output)==9,'affine line count')
    excluded = set(rows)-{(r[0],r[1]) for r in output}
    require(excluded==set(DEGENERATE),'degenerate candidates')
    path = work/'frontier-circles.json'
    path.write_text(json.dumps(output))
    require(digest(path)==ARCHIVE_SHA,'reconstructed archive content or ordering')
    if ARCHIVE.exists():
        require(path.read_bytes()==gzip.decompress(ARCHIVE.read_bytes()),'archive byte comparison')
    print('9339 norm equalities, 7 degenerate, 9332 distinct projective incidences, 9 affine')
    print('Compact factorizations: 4732 of degrees 4+8 and 4600 of degrees 4+4+4')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontier',type=Path)
    parser.add_argument('--backend',type=Path)
    parser.add_argument('--work-dir',type=Path)
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--affine-octics',type=Path,metavar='PAR-FACTORS.JSONL')
    parser.add_argument('--lookup',type=lambda s:int(s,0), metavar='MASK',
                        help='test one monic irreducible degree-6, 8 or 12 place and exit')
    args = parser.parse_args()
    if args.lookup is not None:
        print(json.dumps(QuarticGeometry().lookup(args.lookup)))
        parser.exit()
    if bool(args.frontier)!=bool(args.backend):
        parser.error('--frontier and --backend are used together')
    with TemporaryDirectory() as tmp:
        verify(args.work_dir or Path(tmp),args.jobs,args.frontier,args.backend,args.affine_octics)
