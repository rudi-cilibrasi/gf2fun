"""Compare the literal Seroussi P44 pencil with four numerical cofactor catalogues.

Build the two C++17 programs from the repository root (x86-64, NTL and GMP):

    g++ -O3 -march=native -std=c++17 scripts/check_1229_seroussi_collective_pencils.cpp -lntl -lgmp -o /tmp/p44-geometry
    g++ -O3 -march=native -std=c++17 -fopenmp scripts/check_1229_seroussi_forty_four_catalogues.cpp -lntl -lgmp -o /tmp/p44-match
    python scripts/check_1229_seroussi_forty_four_catalogues.py /tmp/p44-geometry /tmp/p44-match /tmp/p44-work

Python needs NumPy, SymPy and python-flint. A clean work directory regenerates
all three baseline catalogues from the public archives. Hash-checked work files
can be reused. To include the fourth catalogue, generate target.logs with
check_1229_seroussi_real_compact_catalogue.py --work-dir DIR and pass
--real-logs DIR/target.logs. The binary comparison defaults to two CPU threads.
"""
import argparse
from hashlib import file_digest
import os
from pathlib import Path
import subprocess

from check_1229_height_two_cubic_census import circle_logs, model
from check_1229_height_two_norm_pairs import load_json, model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_collective_pencils import check as export_masks
from check_degree_1229 import COFACTOR
from check_factor_base import DATA
from recover_1229_seroussi_quartic_logs import decode_archive

LINEAR = DATA/'degree-1229-height-two-cofactor.h2log'
QUARTIC = DATA/'degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz'
# Text masks are decimal, one per line. Binary H coordinates occupy 160 little-endian
# bytes; each canonical cofactor logarithm occupies 118 little-endian bytes.
HASHES = {
    LINEAR.name: 'e4dc181dbc5cbd98186c3d2ce95763f9f632df3d96f410b9b67bdeb358993e22',
    QUARTIC.name: 'a8233d8ade1cae5b15f73766d5449a09d0f79fe61b93d79d6488cea559ce83f6',
    'places.txt': '9cb453180563e8def48f0947aeb662018cf383e2f7f9dc50e740b5e1fab398c8',
    'coordinates.bin': 'd4cd290e80d70dbb81150b3df3f493b792b02c88db8fb7317ab7e5c9f51474e0',
    'scalar.logbin': '31fb31ff88a164bc46f368543666456e011275fc15e1c910480583644486fe61',
    'cubic.logbin': '64be40c38b27eda91a444842968922710268fc7d89e60c13138d9a6724a199e0',
    'quartic.logbin': 'b2bfd4601777331224a8b5a13e97f2a1dc4f3162aeecb25ddf6f6d8ceba677d0',
    'target.logs': '45c31711e265fce5082f9e3fa12f62b8826e735ad2dfb35b516aee41449dceb5',
}


def check_hash(path, name=None):
    with path.open('rb') as stream:
        digest = file_digest(stream, 'sha256').hexdigest()
    require(digest == HASHES[name or path.name], f'incorrect SHA-256 for {path}')


def write_logs(path, values):
    with path.open('wb') as stream:
        stream.writelines(int(e).to_bytes(118, 'little') for e in values)


def check(args):
    field, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==1024]
    anchor, = [r for r in load_json('degree-1229-height-two-gauss-bridge.json')['elements']
               if r['name']=='W0']
    header = [*model_parameters(field,(6,246)),int(anchor['power_basis_hex'],16)]
    stdin = ' '.join(map(str,header))+'\n'
    work = args.work_dir
    work.mkdir(exist_ok=True,parents=True)
    backend = args.backend.resolve()
    masks, coords = work/'places.txt', work/'coordinates.bin'
    if not masks.exists():
        export_masks(args.geometry_backend,masks)
    check_hash(masks)
    if not coords.exists():
        subprocess.run([backend,'norms',masks,coords], input=stdin,text=True,check=True)
    check_hash(coords)

    check_hash(LINEAR)
    check_hash(QUARTIC)
    scalar, cubic, quartic = [work/f'{name}.logbin' for name in ('scalar','cubic','quartic')]
    if not scalar.exists() or not cubic.exists():
        linear_logs = cofactor_exponents(LINEAR)
        if not scalar.exists():
            write_logs(scalar,linear_logs)
        if not cubic.exists():
            _, cubic_logs = circle_logs(linear_logs,COFACTOR,model())
            write_logs(cubic,cubic_logs)
    if not quartic.exists():
        write_logs(quartic,decode_archive(QUARTIC,b'SCFA',262144))
    banks = [scalar,cubic,quartic]
    for path in banks:
        check_hash(path)
    if args.real_logs:
        check_hash(args.real_logs,'target.logs')
        banks.append(args.real_logs)
    require(args.threads>0,'use a positive thread count')
    subprocess.run([backend,'compare',coords,*banks],input=stdin,text=True,check=True,
                   env={**os.environ,'OMP_NUM_THREADS':str(args.threads)})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('geometry_backend',type=Path)
    parser.add_argument('backend',type=Path)
    parser.add_argument('work_dir',type=Path)
    parser.add_argument('--real-logs',type=Path)
    parser.add_argument('--threads',type=int,default=2)
    check(parser.parse_args())
