"""Replace one quartic line in the published minimum-support Seroussi quintic equation.

Supply the decimal mask/exponent file from check_1229_quintic_mixed_frontier.py
--support-minimum --export FILE, and the compiled degree_1229_dyadic.cpp backend.
"""

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_quintic_mixed_frontier import OPTIMUM, quartic, serialize
from check_1229_seroussi_quartic_halves import signed_identity
from check_1229_seroussi_quintic_pencil import ARCHIVE, require
from check_degree_1229 import COFACTOR
from check_factor_base import polynomial


QUARTIC = 0x1FACC74879F99E8A14BFB
OVERLAP = 0x12813A8C6AF
ALTERNATE = 2095
DIGEST = 'f7a329f05a8664bad94987b702a5268830b7f597f70fa3cbb58739b40bb24705'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontier', required=True, type=Path)
    parser.add_argument('--backend', required=True, type=Path)
    parser.add_argument('--export', type=Path, help='write the new signed equation')
    args = parser.parse_args()
    with gzip.open(OPTIMUM, 'rt') as stream:
        receipt = json.load(stream)
    data = args.frontier.read_bytes()
    require(receipt['quartic_indices'] == [31] and hashlib.sha256(data).hexdigest() == receipt['signed_sha256'],
            'expected the published line-31 minimum')
    terms = Counter(dict(tuple(map(int, line.split())) for line in data.splitlines()))
    model, _ = read_table()
    known = fixed_masks()
    old = quartic(QUARTIC, 31, args.backend, model)
    new = quartic(QUARTIC, ALTERNATE, args.backend, model)
    # The initial quintic equation gives the quartic coefficient -1024.
    terms.update({p: 1024*e for p, e in old.items()})
    residual = {p for p, e in terms.items() if e % COFACTOR and p not in known}
    new_unknowns = {p for p, e in new.items() if e % COFACTOR and p not in known}
    require(len(residual) == 155379 and len(new_unknowns) == 1029 and residual & new_unknowns == {OVERLAP}
            and (terms[OVERLAP], new[OVERLAP]) == (1, 1), 'incorrect overlap')
    terms.subtract({p: 1024*e for p, e in new.items()})
    terms = {p: e for p, e in terms.items() if e}
    unknown = {p for p, e in terms.items() if e % COFACTOR and p not in known}
    require(len(unknown) == 156407 and all(p.bit_length() == 41 for p in unknown)
            and terms[OVERLAP] == -1023, 'incorrect final support')
    target = int(json.loads(ARCHIVE.read_text())['binary_target'], 16)
    signed_identity(target, terms, polynomial(model))
    encoded = serialize(terms).encode()
    require(hashlib.sha256(encoded).hexdigest() == DIGEST, 'new signed digest differs')
    if args.export:
        args.export.write_bytes(encoded)
    print(f'Quartic line {ALTERNATE} gives {len(unknown):,} unresolved degree-40 factors.')
    print('Both quartic rows and the combined quintic equation hold in the original field.')


if __name__ == '__main__':
    main()
