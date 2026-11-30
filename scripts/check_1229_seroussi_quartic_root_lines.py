"""Recover the compact norms from the 262,144 non-invariant affine line orbits
in the Seroussi quartic-root subline. CPython 3.11, NumPy, SymPy, python-flint 0.9.0.

--orders BACKEND runs the NTL degree-12 power checks. Set OMP_NUM_THREADS for
the native phase. The factors and numeric exports in --work-dir can also be
used for the signed frontier replay. Row labels b*q+c represent y=b*x+c in
the polynomial basis of the quadratic constant field.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import gcd, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_place_halves import unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_degree_ten import BASE_LOGS
from check_1229_seroussi_eleven_compact_pencils import native
from check_1229_seroussi_large_places import Q, bits, packed
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_real_compact_catalogue import (
    WIDTH, base_field, digest, hadamard, low_lookup, norm_parameters, write_logs,
)
from check_1229_height_two_norm_pairs import require
from check_degree_1229 import COFACTOR, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from recover_1229_seroussi_quartic_logs import decode_archive

RECEIPT = DATA/'degree-1229-seroussi-quartic-root-lines.json'
MASK = Q-1


class Quadratic:
    """Packed a+b*omega over B with omega²+omega=kappa and omega^q=omega+1."""

    def __init__(self, table, trace):
        self.table = table
        self.kappa = int(np.flatnonzero(trace)[0])
        self.squares = table.diagonal()
        self.inverses = np.zeros(Q, dtype=np.int64)
        for i in range(1,Q):
            self.inverses[i] = np.flatnonzero(table[i]==1)[0]

    def mul(self, x, y):
        x, y = np.asarray(x,dtype=np.int64), np.asarray(y,dtype=np.int64)
        a,b,c,d = x&MASK, x>>10, y&MASK, y>>10
        m = self.table
        ac,bd = m[a,c],m[b,d]
        low = ac^m[self.kappa,bd]
        high = m[a^b,c^d]^ac
        return low.astype(np.int64)^(high.astype(np.int64)<<10)

    def square(self, x):
        return self.mul(x,x)

    def bar(self, x):
        return x^(x>>10)

    def norm(self, x):
        a,b = x&MASK,x>>10
        return self.squares[a]^self.table[a,b]^self.table[self.kappa,self.squares[b]]

    def inverse(self, x):
        return self.mul(self.bar(x),self.inverses[self.norm(x)])


class Pencil:
    def __init__(self):
        self.ring, self.sc = base_field()
        self.table, _, self.trace = base_tables(self.sc)
        self.field = Quadratic(self.table,self.trace)
        k = self.field
        self.eta = np.int64(k.kappa*Q)
        self.beta = np.int64(0)
        term = self.eta
        for _ in range(10):
            self.beta ^= term
            term = k.square(term)
        require(self.beta^k.bar(self.beta)==1, 'the quartic constant has incorrect trace')
        f,g,*_ = circle_basis(self.ring,self.sc)
        a = f[2]*g[0]+g[2]*f[0]
        b = f[1]*g[0]+g[1]*f[0]
        d = f[2]*g[1]+g[2]*f[1]
        lam = (b/d)**(Q//2)
        sig = a/d+lam
        require((bits(lam),bits(sig))==(284,189), 'incorrect deck coordinate')
        self.lam,self.sig = bits(lam),bits(sig)
        x = self.ring.gen()
        h = x*x+x+self.sc[246]
        self.den = self.sc[6]+lam*h
        self.A,self.D = sig*self.den,sig*(x+lam)*h
        self.V = (x+lam)*self.den

    def directions(self):
        # q-conjugation exchanges b and b/(1+b), and exchanges 1 with infinity.
        return [b for b in range(1,Q) if b==1 or b<int(self.table[b,self.field.inverses[b^1]])]

    @staticmethod
    def intercepts(b):
        c = np.arange(Q,dtype=np.int64)
        return c[c<(c^b)]

    def source_logs(self):
        k = self.field
        s = np.arange(Q**2,dtype=np.int64)
        z = k.square(s)^s^self.eta
        linear = k.mul(self.sig,k.inverse(z))
        constant = np.int64(self.table[self.lam,self.lam])^k.mul(linear,self.lam^self.sig)
        # Norm to B of the monic quadratic with conjugate roots above tau+s.
        cross = k.mul(linear,k.bar(constant))
        coefficients = (k.norm(constant),cross^k.bar(cross),k.norm(linear)^constant^k.bar(constant),
                        linear^k.bar(linear))
        masks = np.full(len(s),1<<40,dtype=np.uint64)
        for j,coeff in enumerate(coefficients):
            masks ^= coeff.astype(np.uint64)<<(10*j)
        raw = gzip.decompress((DATA/'degree-1229-seroussi-all-quartic-masks.bin.gz').read_bytes())
        old = np.frombuffer(raw,'<u8')
        order = np.argsort(old)
        indices = order[np.searchsorted(old[order],masks)]
        require(np.array_equal(old[indices],masks) and np.all(np.bincount(indices)==4),
                'the subline does not give all four roots of every published pencil quartic')
        exponents = decode_archive(DATA/'degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz',b'SCFA',1<<18)
        return np.asarray(exponents,dtype=object)[indices]

    def factors(self,b):
        k = self.field
        v = np.int64(1+b*Q)
        d = k.mul(k.bar(v),k.inverse(v))
        h = d^1
        # The first coefficient norm has the form u0+omega*u1+z*V².
        def component(bit):
            lead = self.A*self.A if bit==0 else self.ring.zero()
            return (lead+self.sc[(k.square(d)>>bit)&MASK]*self.D**2+
                    self.sc[(h>>bit)&MASK]*self.V*self.A+
                    self.sc[(k.mul(h,d)>>bit)&MASK]*self.V*self.D)
        u0,u1 = component(0),component(10)
        fixed = u0**2+u0*u1+self.sc[k.kappa]*u1**2
        l0,l1,v4 = self.V**2*u1,self.V**2*u0,self.V**4
        cs = self.intercepts(b)
        s0 = cs<<10
        e = self.beta^k.bar(s0)^k.mul(d,s0)
        z = k.square(e)^k.mul(h,e)^k.mul(self.eta,k.square(h))
        rows = []
        for c,lo,hi,no in zip(cs,z&MASK,z>>10,k.norm(z),strict=True):
            poly = fixed+self.sc[lo]*l0+self.sc[hi]*l1+self.sc[no]*v4
            masks = sorted(packed(p) for p,e in poly.factor()[1] for _ in range(e))
            rows.append((int(b*Q+c),masks))
        return rows

    def pole_log(self):
        low = low_lookup(self.table,np.asarray(cofactor_exponents(BASE_LOGS),dtype=object))
        return int(low[Q+self.lam])

    def affine_logs(self, source):
        values = source.reshape(Q,Q).T.copy()
        dual = sum(self.trace[self.table[:,1<<i]].astype(np.uint16)<<i for i in range(10))
        transform = hadamard(hadamard(values).T.copy()).T
        slices = np.empty((Q,Q),dtype=object)
        slices[:,dual] = transform[dual[self.table],dual]
        sums = hadamard(slices)
        offset = 4*self.pole_log()-2
        for b in self.directions():
            c = self.intercepts(b)
            nums = sums[b,c]
            require(np.all(nums%Q==0), 'nonintegral Walsh inversion')
            if b in (1,2,5):
                direct = source[np.arange(Q)+(self.table[b,:]^c[0])*Q]
                require(nums[0]==sum(direct)*Q, 'sample affine sum')
            yield (nums//Q+offset)*pow(Q,-1,COFACTOR)%COFACTOR

    def circle_log(self, parameters, source, unit, sqrt, pole):
        a,g,gb,c = parameters
        k = self.field
        if a:
            require(a==1 and gb==k.bar(g) and c<Q, 'finite Hermitian form')
            pts = k.bar(g)^k.mul(unit,sqrt[int(k.norm(np.int64(g)))^c])
        else:
            s = np.arange(Q**2,dtype=np.int64)
            pts = np.flatnonzero(k.mul(g,s)^k.mul(gb,k.bar(s))^c==0)
        require(len(pts)==Q+int(bool(a)) and len(np.unique(pts))==len(pts), 'singular source')
        return int((sum(source[pts])+(0 if a else 4*pole)-2)*pow(Q,-1,COFACTOR)%COFACTOR)


def init_worker():
    global worker_pencil
    worker_pencil = Pencil()


def factor_line(b):
    return worker_pencil.factors(b)


def catalogue(pencil, work, jobs, receipt):
    factors = work/'par-factors.jsonl'
    seen,profiles = set(),Counter()
    with factors.open('w') as out, ProcessPoolExecutor(jobs,initializer=init_worker) as workers:
        for rows in workers.map(factor_line,pencil.directions()):
            for row,masks in rows:
                for mask in masks:
                    require(mask not in seen,'a compact prime occurs twice')
                    seen.add(mask)
                profile = tuple((m.bit_length()-1)//10 for m in masks)
                profiles[profile] += 1
                out.write(json.dumps([row,masks],separators=(',',':'))+'\n')
    require(digest(factors)==receipt['factors_sha256'], 'factor catalogue')
    logs = np.concatenate(list(pencil.affine_logs(pencil.source_logs())))
    require(len(set(logs))==len(logs)==Q**2//4 and all(gcd(x,COFACTOR)==1 for x in logs),
            'repeated or nonunit logarithm')
    write_logs(work/'par-logs',logs)
    require(digest(work/'par-logs')==receipt['logs_sha256'], 'affine cofactor logs')
    print('Affine factor profiles',dict(sorted(profiles.items())),flush=True)


def check_orders(work, backend, pencil, receipt):
    # Replay with exactly the polynomial described by each irreducible factor list.
    profiles = []
    with (work/'12.masks').open('wb') as out, (work/'par-factors.jsonl').open() as lines:
        for line in lines:
            _,places = json.loads(line)
            profiles.append('+'.join(str((p.bit_length()-1)//10) for p in places))
            poly = pencil.ring.one()
            for p in places:
                poly *= unpack(p,pencil.ring,pencil.sc)
            mask = packed(poly)
            require(mask>>120==1,'nonmonic degree-12 norm')
            out.write(mask.to_bytes(16,'little'))
    (work/'12.logs').write_bytes((1).to_bytes(WIDTH,'little')+(work/'par-logs').read_bytes())
    paths = [work/f'12.{name}' for name in ('masks','coords','flags','logs')]
    native(backend,['--degree','12',*paths],norm_parameters())
    require(digest(paths[1])==receipt['coordinates_sha256'] and digest(paths[2])==receipt['flags_sha256'],
            'original-field coordinates or orders')
    flags = paths[2].read_bytes()
    require(len(flags)==Q**2//4+1 and flags[0]==0,'invalid primary census')
    counts = Counter(zip(profiles,flags[1:],strict=True))
    expected = {(profile,flag):n for profile,row in receipt['profile_orders'].items()
                for flag,n in enumerate(row) if n}
    require(counts==expected,'incorrect index counts by factorization')
    print('Original-field orders by factorization',dict(sorted(counts.items())),flush=True)


def order_record(mask, exponent, backend):
    index = gcd(exponent,COFACTOR)
    record = {'cofactor_log':str(exponent),'cofactor_index':index}
    if backend:
        degree = (mask.bit_length()-1)//10
        with TemporaryDirectory() as tmp:
            files = [Path(tmp)/n for n in ('masks','coords','flags','logs')]
            files[0].write_bytes(mask.to_bytes(8 if degree<=6 else 16,'little'))
            write_logs(files[3],[1,exponent])
            native(backend,['--degree',str(degree),*files],norm_parameters())
            anchor,flag = files[2].read_bytes()
            require(anchor==0,'anchor order')
            record['group_index'] = index*prod(p for i,p in enumerate(PRIMES) if flag>>i&1)
    return record


def lookup(mask, backend=None):
    from check_1229_seroussi_quartic_root_incidence import QuarticGeometry
    require(mask>0 and mask.bit_length() in (61,81,121), 'expected a packed monic degree-6, 8 or 12 place')
    answer = QuarticGeometry().lookup(mask)
    if answer is None:
        print(json.dumps({'mask':hex(mask),'circle':None}))
        return
    params,factors = answer
    geometry = Pencil()
    k = geometry.field
    unit = np.flatnonzero(k.norm(np.arange(Q**2,dtype=np.int64))==1)
    sqrt = np.zeros(Q,dtype=np.int64)
    sqrt[k.squares] = np.arange(Q)
    total = geometry.circle_log(params,geometry.source_logs(),unit,sqrt,geometry.pole_log())
    out = {'mask':hex(mask),'circle':params,'multiplicity':factors.count(mask)}
    if set(factors)=={mask}:
        exponent = total*pow(len(factors),-1,COFACTOR)%COFACTOR
        out.update(order_record(mask,exponent,backend))
    else:
        from lookup_1229_seroussi_quartic_companion import quartic_log
        partner, = [p for p in factors if p!=mask]
        require(mask>>80==1 and partner>>40==1 and len(factors)==2,'unexpected compact factors')
        compact = unpack(mask,geometry.ring,geometry.sc)*unpack(partner,geometry.ring,geometry.sc)
        out['companion_quartic'] = hex(partner)
        out['product'] = order_record(packed(compact),total,backend)
        companion_log = quartic_log(partner,geometry)
        if companion_log is not None:
            out.update(order_record(mask,(total-companion_log)%COFACTOR,backend))
    print(json.dumps(out,indent=2))


def sparse_search(work, projector, scanner, sparse, receipt):
    from check_1229_height_two_norm_pairs import load_json
    from check_1229_norm_power_transfers import check_field_samples
    record = load_json('degree-1229-norm-power-transfers.json')
    require(digest(sparse)==record['projected_polynomial_sha256']['sparse'],'sparse projection bank')
    model, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==Q]
    modulus = int(model['modulus_hex'],16)
    coords,projected = work/'12.coords',work/'12.poly'
    require(digest(coords)==receipt['coordinates_sha256'],'degree-12 coordinate bank')
    if not projected.exists() or digest(projected)!=receipt['projected_sha256']:
        native(projector,['--projected-polynomials',coords,str(1<<18),projected],[modulus,KNOWN])
        require(digest(projected)==receipt['projected_sha256'],'degree-12 projections')
    check_field_samples(coords,projected,1<<18,polynomial(modulus))
    a,b = record['maximum_odd_powers']
    result = subprocess.run([scanner.resolve(),'--quartic-root-lines',sparse,projected,str(a),str(b)],
                            text=True,capture_output=True,check=True)
    require(result.stdout.strip()==receipt['sparse_scan'],'sparse-root power search')
    print(result.stdout,end='')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work-dir',type=Path)
    p.add_argument('--lookup',type=lambda v:int(v,0),help='test one irreducible place of degree 6, 8 or 12')
    p.add_argument('--sparse-search',type=Path,nargs=3,metavar=('PROJECTOR','SCANNER','SPARSE_POLY'))
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--orders',type=Path)
    args = p.parse_args()
    if args.lookup is not None:
        lookup(args.lookup,args.orders)
        return
    if not args.work_dir:
        p.error('--work-dir is required for catalogue or transfer replay')
    args.work_dir.mkdir(parents=True,exist_ok=True)
    data = json.loads(RECEIPT.read_text())
    if args.sparse_search:
        sparse_search(args.work_dir,*args.sparse_search,data)
        return
    geometry = Pencil()
    catalogue(geometry,args.work_dir,args.jobs,data)
    if args.orders:
        check_orders(args.work_dir,args.orders,geometry,data)


if __name__=='__main__':
    main()
