"""Replay the split affine pencils for all 2,080 exceptional degree-32 inputs."""
import argparse
import gzip
import json
import subprocess
from pathlib import Path

from check_1229_q256_cubic_cover import half_field_inputs
from check_factor_base import DATA
from period_coordinate import mask_of


def check(backend):
    masks = sorted(mask_of(h) for h, _, _, _ in half_field_inputs())
    with gzip.open(DATA / 'degree-1229-q256-affine-sources.json.gz', 'rt') as stream:
        scales = json.load(stream)
    if len(set(masks)) != 2080 or len(masks) != len(scales) or any(type(a) != int or not 0 < a < 2**32 for a in scales):
        raise ArithmeticError('incorrect affine-source certificate dimensions')
    model, = (r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==256)
    lines = [str(int(model['modulus_hex'],16)), *(f'{p} {a}' for p,a in zip(masks,scales))]
    result = subprocess.run([backend.resolve()],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    rows, others = map(int,result.stdout.split())
    if (rows, others) != (2080, 541784):
        raise ArithmeticError('incomplete affine-source replay')
    print(f'All {rows:,} exceptional inputs have a checked field identity with a single exceptional factor.')
    print(f'The certificates use {others:,} distinct other irreducible factors.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    check(parser.parse_args().backend)
