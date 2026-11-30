"""Compare height-two linear norms and their translates with sparse-root powers.

Build check_1229_height_two_sparse_transfers.cpp with C++17, -O3 -march=native
-fopenmp and NTL. Supply the binary tables from the following public replays:

* signed.bin and labels.bin from check_1229_height_two_norm_pairs.py;
* the trace cache from check_1229_partner_differences.py --cache;
* the projected image and identity arrays from check_1229_conjugate_power_transfers.cpp,
  using its scan mode and the coordinates from check_1229_common_roots.py.

The native comparison streams the three sparse tables and uses under 600 MiB.
The optional --trace-pairs executable is built from check_1229_height_two_trace_pairs.cpp.
Pass --projected-roots sparse.bin from check_1229_quaternary_two_factor_search.cpp
in sparse mode. The additional all-translation pass uses approximately 5 GiB.
"""
import argparse
import json
import os
import re
from pathlib import Path
import struct
import subprocess

from check_1229_height_two_norm_pairs import (
    CERTIFICATE, CYCLOTOMIC, digest, load_json, require, targets,
)
from check_1229_partner_differences import check_digest
from check_degree_1229 import GROUP, N
from check_factor_base import DATA
from period_coordinate import mask_of


def canonical(value):
    return mask_of(value+CYCLOTOMIC if value[0] else value)


def field_signatures(u, v):
    """Direct field traces in the symmetric cyclotomic basis."""
    mask = (1 << (N+1))-2

    def trace(value):
        return (canonical(value) & mask).bit_count() % 2

    a = u
    b, c = (x.pow_mod(1949, CYCLOTOMIC) for x in (u,v))
    u2, v2 = u*u % CYCLOTOMIC, v*v % CYCLOTOMIC
    low = high = 0
    for j in range(64):
        low |= trace(a) << j
        high |= (trace(b) ^ trace(c)) << j
        a, b, c = a*u2 % CYCLOTOMIC, b*u2 % CYCLOTOMIC, c*v2 % CYCLOTOMIC
    return low,high


def word(path, index):
    with path.open('rb') as file:
        file.seek(8*index)
        return struct.unpack('<Q',file.read(8))[0]


def controls(cert, short, gold):
    field, = (r for r in load_json('degree-1229-frobenius-models.json') if r['q']==1024)
    images = targets(cert,field)
    rows = []
    for name, kind, slot in [
        ('r',0,0),('lift99',0,5),('r',0,2),('lift99',0,7),
        ('lift99',1,0),('r',1,78),('lift99',1,1225),('r',1,525)
    ]:
        row = cert['targets'][name]
        root = images['inverse-'+name] if row['side'] else images[name]
        if kind == 0:
            exponent = (2*(slot%4)+1)*(1 if slot<4 else -1)
        else:
            exponent = (1 << (2+slot//2))+(1 if slot%2==0 else -1)
        u = root.pow_mod(exponent % GROUP,CYCLOTOMIC)
        v = u.xgcd(CYCLOTOMIC)[1] % CYCLOTOMIC
        low, high = field_signatures(u,v)
        columns = (8,1226)[kind]
        require((low,high)[kind] == word((short,gold)[kind],columns*row['row']+slot),
                'independent sparse-root control does not match its archived signature')
        rows.append(f'{canonical(u)} {canonical(v)} {low} {high}')
    return '\n'.join(rows)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('norm_directory',type=Path)
    parser.add_argument('short_cache',type=Path)
    parser.add_argument('projected_images',type=Path)
    parser.add_argument('projected_identities',type=Path)
    parser.add_argument('--trace-pairs',type=Path)
    parser.add_argument('--projected-roots',type=Path)
    parser.add_argument('--cubic-projections',type=Path,
                        help='also test every irreducible circle cubic against the sparse-power tables')
    parser.add_argument('--jobs',type=int,default=3)
    args = parser.parse_args()
    require(args.jobs>0, 'invalid job count')
    require(bool(args.trace_pairs)==bool(args.projected_roots), 'supply both all-translation inputs')
    cert = json.loads(CERTIFICATE.read_text())
    signed, labels = (args.norm_directory/name for name in ('signed.bin','labels.bin'))
    require(digest(signed)==cert['sha256']['signed'] and digest(labels)==cert['sha256']['labels'],
            'incorrect signed endpoint or scalar-label archive')
    check_digest(args.short_cache)
    require(all(tag != (1 << 64)-1 for tag, in struct.iter_unpack("<Q",args.short_cache.read_bytes())),
            "the unit signature occurs in the sparse short-power table")
    atlas = json.loads((DATA/'degree-1229-generator-trace-powers.json').read_text())['projected']
    require(digest(args.projected_images)==atlas['images_sha256'] and
            digest(args.projected_identities)==atlas['identities_sha256'], 'incorrect sparse transfer atlas')
    check = controls(cert,args.short_cache,args.projected_images)
    subprocess.run([args.backend.resolve(),signed,labels,args.short_cache,args.projected_images,
                    args.projected_identities],input=check,text=True,check=True,
                   env=dict(os.environ,OMP_NUM_THREADS=str(args.jobs)))
    if args.cubic_projections:
        census=load_json('degree-1229-height-two-cubic-census.json')
        require(digest(args.cubic_projections)==census['cubic_projections_sha256'],'incorrect cubic norm bank')
        subprocess.run([args.backend.resolve(),'--cubics',args.cubic_projections,args.short_cache,
                        args.projected_images,args.projected_identities],input=check,text=True,check=True,
                       env=dict(os.environ,OMP_NUM_THREADS=str(args.jobs)))
    if args.trace_pairs:
        receipt = json.loads((DATA/'degree-1229-sparse-root-products.json').read_text())
        require(digest(args.projected_roots)==receipt['projected_sha256'], 'incorrect projected sparse roots')
        result = subprocess.run([args.trace_pairs.resolve(),signed,args.projected_roots,labels,str(args.jobs)],
                                capture_output=True,text=True,check=True)
        for prefix in ('pairs 134348544 products 268697088',
                       'target orbit windows 785535014 candidate keys 0','exact matches 0'):
            require(re.search('^'+prefix+r'(?:\s|$)',result.stdout,re.MULTILINE) is not None,
                    'incomplete all-translation search')
        print(result.stdout.rstrip())


if __name__ == '__main__':
    main()
