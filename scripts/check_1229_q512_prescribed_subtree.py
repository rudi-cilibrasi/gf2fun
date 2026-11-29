"""Replay the other 515 branches of the first prescribed Product denominator.

Pass the NTL executable compiled from check_1229_q512_norm_root_descent.cpp.
An optional --screen executable built from check_1229_q512_terminal_quadratics.cpp
rechecks which degree-18 places admit fully split compact rows.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

from check_1229_q512_norm_denominators import (
    DATA, GROUP, Q, coefficient_pair, degree, line, model_field, packed, polynomial, read_archive,
    read_norm_logs, require, unpack,
)
from check_1229_quaternary_fibre_logs import NORM
from check_1229_weight99_mixed_halving import expand_parent, original_field_check, signed_rows


def expand(backend, rows, workers):
    """The NTL replay emits 513 source and three compact roots for each pencil."""
    def batch(chunk):
        text = subprocess.check_output([backend], input=''.join(map(line,chunk)), text=True)
        lines = text.splitlines()
        require(len(lines) == 516*len(chunk), 'incomplete pencil replay')
        for i in range(len(chunk)):
            block = [tuple(map(int,s.split())) for s in lines[516*i:516*(i+1)]]
            require(Counter(row[0] for row in block) == {1:513,-1:3}, 'incorrect source or compact count')
            yield chunk[i][:2], block

    groups = [rows[i::workers] for i in range(min(len(rows),workers))]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        # Materialize within each worker so the NTL calls run concurrently.
        for group in pool.map(lambda chunk: list(batch(chunk)),groups):
            yield from group


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--screen', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    require(args.jobs >= 1, 'invalid worker count')
    backend = args.backend.resolve()
    with gzip.open(DATA/'degree-1229-q512-prescribed-subtree.json.gz','rt') as f:
        data = json.load(f)
    prescribed = json.loads((DATA/'degree-1229-q512-prescribed-quartics.json').read_text())
    pin = tuple(data['prescribed'])
    target = data['target']
    root, = [r for r in read_archive('root-descent')['records'] if r['name'] == target]
    choice, = [r for r in prescribed['rows'] if r['target'] == target and tuple(r['place']) == pin]
    bottom, = [unpack((a,b)) for d,m,a,b in root['denominator_factors'] if (d,m) == (72,1)]
    field,omega = model_field(669,20,q=Q)

    def norm(pair):
        return (polynomial(pair[0])+omega*polynomial(pair[1])).pow_mod(NORM, field)

    first = expand_parent(backend,bottom,72,Q,choice['matrix'])
    original_field_check(backend,field,omega,norm(bottom).pow_mod(Q,field),first)
    for pole in ((2,0),(3,0)):
        require(first.pop(pole) == Q*36, 'wrong first-level pole')
    require(first.pop(pin) == 1, 'wrong prescribed source exponent')
    parents = [tuple(r) for r in data['parents']]
    require(len(parents) == len(first) == 515 and {r[:2] for r in parents} == first.keys(),
            'incorrect remaining degree-36 sources')
    require(Q**2*36+Q*18*sum(first.values()) == 0, 'second-level poles did not cancel')
    counts = Counter()
    for place,block in expand(backend,parents,args.jobs):
        for side,m,u,v in block:
            require(m == 1 and degree((u,v)) == 18, 'incorrect degree-18 orbit')
            counts[u,v] += first[place]*(1 if side == 1 else -Q)
    counts = {k:v for k,v in counts.items() if v}
    require(sha256(signed_rows(counts).encode()).hexdigest() == data['degree_18_sha256'] and
            Counter(counts.values()) == {int(k):v for k,v in data['degree_18_exponents'].items()},
            'degree-18 signed census differs')

    with gzip.open(DATA/'degree-1229-quaternary-norm-gauss-residues.bin.gz','rb') as stream:
        require(struct.unpack('<4sIBB',stream.read(10)) == (b'G4B1',245974,11,13),
                'incorrect full-log catalogue header')
        catalogue = {int.from_bytes(record,'little') for record, in struct.iter_unpack('<11s13x',stream.read())}
    prior18 = {coefficient_pair(mask) for mask in catalogue if (mask.bit_length()-1)//2 == 18}
    previous = {unpack(row[:2]) for r in read_archive('denominators').values() for row in r['terminal']}
    require(len(catalogue) == 245974 and len(prior18) == 7252 and len(previous) == 179
            and counts.keys().isdisjoint(prior18 | previous), 'overlap with earlier full norm logs')

    logs = read_norm_logs(9)
    pole = logs[4]+logs[5]
    anchor = norm((2,0))
    numeric = {tuple(r[:2]):(r[2],int(r[3])) for r in data['numerical']}
    rows = [tuple(r[:2]+r[4:]) for r in data['numerical']]
    require(len(numeric) == len(rows) == 86, 'incomplete numerical table')
    if args.screen:
        text = subprocess.check_output([args.screen.resolve(),'--all'],
                                       input=''.join(map(line,sorted(counts))),text=True)
        candidates = set()
        others = Counter()
        for r in text.splitlines():
            family,*entries = r.split()
            require(family in ('A','C','V') and len(entries) in (6,9), 'unknown screen row')
            if len(entries) == 9:
                others[int(entries[4])] += 1
            else:
                require(int(entries[3]) == 1, 'inconsistent numerical multiplicity')
                candidates.add(tuple(map(int,entries[-2:])))
        require(candidates == numeric.keys() and others == dict(zip((2,3),data['companion_counts'])),
                'terminal screen differs')
    offset = 0
    for place,block in expand(backend,rows,args.jobs):
        e = 9*Q*pole
        for side,m,u,v in block:
            d = degree((u,v))
            require(d > 0 and m*d == 9, 'incorrect linear child orbit')
            e += m*(1 if side == 1 else -Q)*logs[packed((u,v))]
        e = e*pow(Q,-1,GROUP) % GROUP
        outer = counts.pop(place)
        require((outer,e) == numeric[place] and gcd(e,GROUP) == 1 and anchor.pow_mod(e,field) == norm(place),
                'incorrect numerical logarithm')
        offset += outer*e
    require(offset % GROUP == int(data['numerical_offset']) and len(counts) == data['remaining'] == 265638,
            'incorrect numerical contribution or residual count')
    remaining = norm(bottom).pow_mod(Q**2,field)*norm(pin).pow_mod(-Q % GROUP,field) % field
    remaining = remaining*anchor.pow_mod(-offset % GROUP,field) % field
    original_field_check(backend,field,omega,remaining,counts)
    print('Verified 515 Product denominator pencils, cancellation of both poles, and 86 primitive norm logarithms.')
    print('The original-field product has 265,638 residual degree-18 places.')


if __name__ == '__main__':
    main()
