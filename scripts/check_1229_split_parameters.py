"""Replay numerical logarithms and sparse searches for binary split-cubic parameters.

Verify all 95 positive input masks, multiplicative primitivity of their images,
and the three roots of every reconstructed cubic.
--factor-logs DIR reruns the exhaustive 178,167-input factor test on the
authenticated individual.txt from check_1229_complete_real_secants.py --export.
--backend EXE runs the 265 supplemental inputs and two actual split-fibre
controls with the adjacent C++17/NTL program. Add --references FILE for the
1,371,528-reference census (elements.bin from check_1229_conjugate_power_transfers.py).
Alternatively --projective-logs DIR rebuilds this file from the --export
directory of check_1229_real_projective_logs.py. Requires python-flint.
"""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import subprocess
from collections import defaultdict
from functools import cache
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


RECEIPT = DATA / 'degree-1229-split-parameters.json'
EXTRA_CIRCLES = {0x11bbb, 0x133c5, 0x17c85, 0x1e947d5}
LOG_DIGEST = 'ead2b65dcaa7a2d83856376a090f56bb5f0052116fe89c9cdac4a8da53645d23'


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def factor_log(poly, logs):
    value = 0
    for f, e in poly.factor()[1]:
        mask = mask_of(f)
        if mask not in logs:
            return None
        value += int(e)*logs[mask]
    return value % GROUP


def verify_logs(record, field, full_export):
    logs = full_logarithms()
    g = polynomial(2)

    @cache
    def power(e):
        return g.pow_mod(e % GROUP, field)

    for p, e in record['supplemental_logs'].items():
        p, e = int(p), int(e)
        require(p not in logs and 0 <= e < GROUP and power(e) == polynomial(p),
                'wrong supplemental field logarithm')
        logs[p] = e
    positives = record['positive_inputs']
    require(len(positives) == 95 and positives == sorted(set(positives)), 'invalid positive input set')
    if full_export:
        payload = (full_export/'individual.txt').read_bytes()
        metadata = json.loads((DATA/'degree-1229-complete-real-secants.json').read_text())['tables']['individual']
        require(hashlib.sha256(payload).hexdigest() == metadata['sha256'], 'incorrect secant export')
        full = dict(tuple(map(int, row.split())) for row in payload.splitlines())
        require(len(full) == metadata['rows'] == 178163 and logs.keys()-full.keys() == EXTRA_CIRCLES
                and all(full[p] == logs[p] for p in full.keys() & logs.keys()), 'incompatible secant logs')
        logs.update(full)
    inputs = sorted(logs) if full_export else positives
    both, rows = 0, []
    inv3 = pow(3, -1, GROUP)
    for mask in inputs:
        p = polynomial(mask)
        l, b = logs[mask], factor_log(p+1, logs)
        if b is None:
            continue
        both += 1
        d = factor_log(p*p+p+1, logs)
        if d is None:
            continue
        beta = (l-b-d) % GROUP
        split = (d-2*inv3*(l+b)) % GROUP
        rows.append((mask,l,b,d,beta,split))
        require(gcd(beta,GROUP) == gcd(split,GROUP) == 1, 'nonprimitive reconstructed image')
        require((power(beta)*(p**3+1)) % field == p, 'incorrect beta exponent')
        s, t = power(split), power(-inv3*(l+b))
        for u in (t, p*t % field, (p+1)*t % field):
            require((u*(u*u+s)) % field == 1, 'incorrect split-parameter exponent')
    encoded = ''.join(' '.join(map(str,row))+'\n' for row in rows).encode('ascii')
    require([r[0] for r in rows] == positives and hashlib.sha256(encoded).hexdigest() == LOG_DIGEST
            and len({r[4] for r in rows}) == 95 and len({r[5] for r in rows}) == 94,
            'incorrect positive logarithms')
    if full_export:
        require(len(inputs) == 178167 and both == 5437, 'incorrect exhaustive factor-log counts')
        print('Checked 178,167 masks. Exactly 5,437 give logs of both P and P+1, and 95 also give the quadratic.')
    print('Verified the full field identities for 95 distinct primitive beta values and 94 distinct primitive split parameters.')
    return set(inputs)


def supplemental_references(field):
    g = polynomial(2)
    seeds = [1] + [2**h+1 for h in range(53,282) if all(h%i for i in range(2,isqrt(h)+1))]
    masks = [mask_of(g.pow_mod(e,field)) for e in seeds]
    poles = json.loads((DATA/'degree-1229-seroussi-prescribed-poles.json').read_text())
    by_parent = defaultdict(list)
    for parent, _, pole, _ in poles['rows']:
        by_parent[parent].append(int(pole,16))
    multipliers = sorted(int(p,16) for p in poles['pole_logs'])
    ratios = sorted(tuple(v) for v in by_parent.values() if len(v) == 2)
    scale = polynomial(10).pow_mod(50*1024,field)
    masks.extend(mask_of(polynomial(p)*scale % field) for p in multipliers)
    for a, b in ratios:
        common, inverse, _ = polynomial(a).xgcd(field)
        require(common == 1, 'pole quotient has a zero denominator')
        masks.append(mask_of(polynomial(b)*inverse % field))
    require((len(seeds),len(multipliers),len(ratios)) == (46,214,5), 'incorrect supplemental references')
    encoded = b''.join(mask.to_bytes(154,'little') for mask in masks)
    require(hashlib.sha256(encoded).hexdigest() == 'ef1a14e931f1b8a49e6eb4c3b36bb8bb8ed0b539bf6c556890c0275feb1911aa',
            'supplemental coordinates differ from the full-exponent reconstruction')
    return encoded


def sparse_scan(args, record, model, work, inputs):
    taps_file = work/'targets.txt'
    support = gzip.decompress(SUPPORTS.read_bytes())
    require(hashlib.sha256(support).hexdigest() == SUPPORT_DIGEST, 'incorrect sparse supports')
    with taps_file.open('w') as out:
        for row in csv.DictReader(io.StringIO(support.decode('ascii'))):
            t = tuple(int(row[k]) for k in 'abc')
            print(*t, file=out)
            print(*(N-e for e in reversed(t)), file=out)
    controls = sorted((int(id),int(value,16)) for id,value in record['control_roots'].items())
    require([id for id,_ in controls] == [7,2426], 'incorrect control indices')
    params = str(model)+'\n'+''.join(f'{id} {point}\n' for id,point in controls)

    def run(path, count, direct_start):
        require(path.stat().st_size == 154*count, 'incorrect reference length')
        proc = subprocess.run([args.backend.resolve(),taps_file,path,str(direct_start)],
                              input=params, text=True, capture_output=True, check=True,
                              env={**os.environ,'OMP_NUM_THREADS':str(args.jobs)})
        hits = sorted(tuple(map(int,row.split())) for row in proc.stdout.splitlines())
        expected = [(count,0,0,7),(count+1,6,0,7),(count+2,0,1,2426),(count+3,6,0,2426)]
        require(hits == expected, f'unexpected sparse match or missing control: {hits}')
        print(f'Only the four planted cubic-root and ratio identities matched among {count:,} references.')

    short = work/'supplement.bin'
    short.write_bytes(supplemental_references(polynomial(model)))
    run(short,265,0)
    path = args.references
    if args.projective_logs:
        from check_1229_conjugate_power_transfers import build_references
        path = work/'references.bin'
        require(build_references(args.projective_logs,path) == model, 'reference model differs')
    if path:
        metadata = json.loads((DATA/'degree-1229-conjugate-power-transfers.json').read_text())
        with path.open('rb') as stream:
            require(hashlib.file_digest(stream,'sha256').hexdigest() == metadata['reference_element_sha256'],
                    'incorrect full reference catalogue')
            stream.seek(0)
            missing = set(inputs)
            while block := stream.read(154*8192):
                for i in range(0,len(block),154):
                    missing.discard(int.from_bytes(block[i:i+154],'little'))
            require(not missing, 'a tested logarithm input is missing from the reference catalogue')
        run(path,1371528,1304685)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--factor-logs', type=Path, help='recompute exhaustive counts from the complete real-secant export')
    parser.add_argument('--backend', type=Path, help='run the NTL scanner on supplemental inputs and controls')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--references', type=Path, help='also scan the 1,371,528 public reference masks')
    source.add_argument('--projective-logs', type=Path, help='rebuild and scan the full references from projected pencil logs')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1 or ((args.references or args.projective_logs) and not args.backend):
        parser.error('positive --jobs and a --backend for reference scans are required')
    record = json.loads(RECEIPT.read_text())
    model = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    inputs = verify_logs(record,polynomial(model),args.factor_logs)
    if args.backend:
        with TemporaryDirectory() as tmp:
            sparse_scan(args,record,model,Path(tmp),inputs)


if __name__ == '__main__':
    main()
