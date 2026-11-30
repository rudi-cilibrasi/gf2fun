"""Check collective projective elimination for the literal Seroussi degree-44 place.

Build check_1229_seroussi_collective_pencils.cpp with C++17, -O3, -lntl and -lgmp.
Pass its executable as the sole argument. The driver uses python-flint.
"""
import argparse
import json
from pathlib import Path
import subprocess

from check_1229_height_two_place_halves import absolute_parent, unpack
from check_1229_seroussi_large_places import read_model
from check_factor_base import DATA


def check(backend, masks=None):
    _, field, scalars, _, _ = read_model()
    literal = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    mask, = [int(m,16) for d,e,m in literal['factors'] if (d,e)==(44,1)]
    place = unpack(mask,field.context(),scalars)
    command = [backend.resolve()]
    if masks is not None:
        command.extend(['--export-masks',masks])
    subprocess.run(command,input=f'44 {absolute_parent(place)} {mask}\n',text=True,check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('--export-masks',type=Path,help='write the ordered parent, sources and compact')
    args = parser.parse_args()
    check(args.backend,args.export_masks)
