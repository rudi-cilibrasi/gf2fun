"""Verify the 682 optional transfers and uniform density estimates.

Pass the signed export of check_1229_seroussi_fifteen_fibre_transfers.py
and the C++17 NTL backends check_1229_seroussi_quartic_orders.cpp
and check_1229_fifteen_density.cpp.
Requires python-flint 0.9.0, NumPy and SymPy.
"""
import argparse
import subprocess
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_eleven_circle_logs import direct
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_odd_cubic_constants import product
from check_degree_1229 import COFACTOR as C, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


def coordinates(backend, masks, degree, logs=None):
    raw = b'' if logs is None else b''.join(logs[m].to_bytes(118,'little') for m in masks)
    data, flags = direct(backend, [(m,) for m in masks], raw, degree)
    if logs is not None:
        require(not any(flags) and all(0 <= logs[m] < C and gcd(logs[m],C)==1 for m in masks),
                'nonprimitive individual norm')
    return {m:polynomial(int.from_bytes(data[160*i:160*i+160],'little')) for i,m in enumerate(masks)}


def transfers(args):
    fold = read_data('seroussi-fifteen-fibre-transfers.json.gz')
    receipt = read_data('fifteen-density.json')
    compact = read_data('seroussi-fifteen-compact-logs.json.gz')['places']
    logs = {int(m):int(e) for m,e in (compact | receipt['extra']).items()}
    delta = {int(m):w for m,w in receipt['change'].items()}
    weights = {}
    digest = sha256()
    with args.terms.open('rb') as src:
        for line in src:
            digest.update(line)
            m,w = map(int,line.split())
            if m in logs or m in delta:
                weights[m] = w
    require(digest.hexdigest()==fold['residual_sha256'] and len(delta)==20 and
            not delta.keys() & logs.keys() and delta.keys() <= weights.keys(), 'invalid folded terms')
    cubics = sorted(m for m in weights if m in logs and m>>30==1)
    quartics = sorted(m for m in weights if m in logs and m>>40==1)
    require((len(cubics),len(quartics))==(649,33) and sum(weights[m]==w for m,w in delta.items())==10
            and fold['residual_count']-692==1836111, 'invalid support reduction')
    values = coordinates(args.backend,cubics,3,logs) | coordinates(args.backend,quartics,4,logs)
    pairs = coordinates(args.backend,sorted(delta),3)
    field,base = binary_field()

    def check(z,e):
        require(z.pow_mod(KNOWN,field)==base.pow_mod(e*KNOWN,field) and gcd(e,C)==1 and
                all(z.pow_mod(GROUP//p,field)!=1 for p in PRIMES), 'failed projection or order')

    def power(v,w):
        z = v.pow_mod(abs(w),field)
        return z if w>0 else z.xgcd(field)[1]

    z,e = polynomial(1),receipt['change_log']
    for m,w in delta.items():
        z = z*power(pairs[m],w)%field
    check(z,e)
    switches = []
    for m,v in values.items():
        term = power(v,weights[m])
        offset = weights[m]*logs[m]%C
        switches.append((term,offset))
        z,e = z*term%field,(e+offset)%C
    check(z,e)
    for name,sign in [('folded_fifteen',1),('folded_whole',-1)]:
        row = fold['multipliers'][name]
        u = polynomial(int(row['coordinate'],16))
        check(u*(z if sign==1 else z.xgcd(field)[1])%field,(int(row['log'])+sign*e)%C)
    print('Verified 682 individual orders, the ten simultaneous pair changes and both updated multipliers.',flush=True)
    return switches,field,base,(int(fold['multipliers']['folded_whole']['log'])-e)%C


def small_prime(p,logs):
    require(len(logs)==128 and all(0<=x<p for x in logs),'invalid prime residues')
    # Pack the coefficients of the cyclic generating function without carries.
    width = len(logs)+1
    mask = (1<<width)-1
    bits = width*p
    block = (1<<bits)-1
    counts = 1
    for x in logs:
        shift = width*x
        counts += ((counts<<shift)&block) | (counts>>(bits-shift))
    peak = max((counts>>(width*i))&mask for i in range(p))
    require(peak=={36871:9228997502669807259455412652152425,
                   46703:7286092262187406878859710432521990}[p],'incorrect maximum multiplicity')
    print(p,peak,flush=True)
    return Fraction(peak,1<<len(logs))


def squares(half):
    signed = [0]
    for e in half:
        # Append precisely the sums whose last nonzero sign is positive here.
        signed.extend((x+e)%C for x in signed+[-y for y in signed[1:]])
    return [x*x%C for x in signed[1:]]


def block(logs,offset):
    # Undo any of the first 24 absorptions in the fully reduced equation.
    def sums(half):
        values = [0]
        for x in half:
            values += [(v+x)%C for v in values]
        return values

    ring = fmpz_mod_poly_ctx(C)
    f = product([ring([v,1]) for v in sums(logs[::2])])
    points = [(v+offset)%C for v in sums(logs[1::2])]
    require(all(gcd(int(y),C)==1 for y in f.multipoint_evaluate(points)), 'nonunit block multiplier')
    print('All 2^24 whole-root multipliers in the selected block have unit cofactor logs.',flush=True)


def cofactor(logs):
    ring = fmpz_mod_poly_ctx(C)
    a,b = squares(logs[::2]),squares(logs[1::2])
    require(len(a)==len(b)==265720,'incorrect half lists')
    f = product([ring([-x,1]) for x in a])
    g = 1
    for x in a+b+f.multipoint_evaluate(b):
        g = g*int(x)%C
    require(gcd(g,C)==1,'nonunit subset difference')
    print('Separated all subset sums modulo every prime dividing C.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terms',type=Path)
    parser.add_argument('backend',type=Path)
    parser.add_argument('density_backend',type=Path)
    args = parser.parse_args()
    switches,field,base,offset = transfers(args)
    terms,logs = zip(*switches)
    inputs = [mask_of(field),mask_of(base),*PRIMES,*map(mask_of,terms[:128])]
    output = subprocess.check_output([args.density_backend.resolve()],text=True,
                                     input=' '.join(map(str,inputs))+'\n').splitlines()
    require(len(output)==3 and output[2]=='separated','incomplete projection checks')
    bound = sum(small_prime(p,list(map(int,row.split()))) for p,row in zip(PRIMES[:2],output[:2]))
    bound += Fraction(15,2**24)
    require(2*bound < Fraction(1,10000),'density bound failed')
    print('Joint failure upper bound',float(2*bound),flush=True)
    block(logs[:24],offset)
    cofactor(logs[:24])


if __name__=='__main__':
    main()
