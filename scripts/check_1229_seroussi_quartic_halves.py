"""Eliminate every relative quartic from the certified Seroussi quintic pencil."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from math import gcd
from pathlib import Path

from check_1229_dyadic import native_rows
from check_1229_factor_base_orders import read_table
from check_1229_seroussi_quintic_pencil import ARCHIVE, reconstruct, require
from check_factor_base import DATA, polynomial


RECEIPT = DATA / 'degree-1229-seroussi-quartic-halves.json'


def signed_identity(target, terms, field, power=1024**2):
    """Group equal exponents before checking the complete signed product."""
    buckets = defaultdict(lambda: polynomial(1))
    for mask, exponent in terms.items():
        buckets[exponent] = buckets[exponent]*polynomial(mask) % field
    left, right = polynomial(target).pow_mod(power, field), polynomial(1)
    for exponent, product in buckets.items():
        if exponent < 0:
            left = left*product.pow_mod(-exponent, field) % field
        else:
            right = right*product.pow_mod(exponent, field) % field
    require(left == right and not left.is_zero(), 'composed degree-1229 field identity failed')


def verify(backend, jobs, export):
    require(jobs >= 1, 'positive worker count required')
    quintic = json.loads(ARCHIVE.read_text())
    terms, receipt = reconstruct(quintic)
    require(json.loads(json.dumps(receipt)) == quintic['receipt'], 'wrong incoming quintic identity')
    places = sorted(m for m in terms if (m.bit_length()-1)//gcd(m.bit_length()-1, 20) == 4)
    archive = json.loads(RECEIPT.read_text())
    indices = archive['lines']
    require(len(places) == len(indices) == 263 and all(p.bit_length() == 81 for p in places)
            and all(type(i) is int and i > 0 for i in indices), 'wrong quartic frontier or line indices')
    request = list(zip(places, indices, strict=True))
    field_mask, logs = read_table()
    field = polynomial(field_mask)
    quartics = set(places)
    remaining = Counter({p: 1024*e for p, e in terms.items() if p not in quartics})

    def batch(rows):
        return native_rows(backend, 'expand-lines', field_mask, rows)

    sources = Counter()
    residuals = Counter()
    seen = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        work = (request[i::jobs] for i in range(min(len(request), jobs)))
        for rows in pool.map(batch, work):
            for p, c, s, r in rows:
                d = c.bit_length()-1
                require(p in terms and p.bit_length() == 81 and d > 0 and 40 % d == 0
                        and min(s, r) >= 0 and s+r > 0 and (p, c) not in seen, 'invalid half-degree child')
                seen.add((p, c))
                sources[p] += d*s
                residuals[p] += d*r
                remaining[c] += terms[p]*(s-1024*r)
    for p in places:
        require(sources[p] in (40*1024, 40*1025) and residuals[p] % 40 == 0
                and 0 <= residuals[p] <= 4*40, 'incomplete half-degree pencil')
        remaining[2] += 40*1024*terms[p]
        remaining[3] += 80*1024*terms[p]
    remaining = {p: e for p, e in remaining.items() if e}
    signed_identity(int(quintic['binary_target'], 16), remaining, field)
    unknown = Counter((p.bit_length()-1)//gcd(p.bit_length()-1, 20) for p in remaining if p not in logs)
    require(set(unknown) <= {2, 3}, 'a quartic survived the composed substitution')
    lines = ''.join(f'{p} {e}\n' for p, e in sorted(remaining.items()))
    digest = hashlib.sha256(lines.encode()).hexdigest()
    require(digest == archive['signed_sha256'], 'signed quartic expansion differs from archive')
    print(f'Field-verified {len(places)} quartic pencils, maximum line index {max(indices)}.')
    print(f'Composed signed support {len(remaining)}, known masks {sum(p in logs for p in remaining)}.')
    print('Remaining unknowns by relative degree:', dict(sorted(unknown.items())))
    print('Signed expansion SHA256:', digest)
    if export:
        export.write_text(lines)
    return remaining


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', required=True, type=Path, help='compiled scripts/degree_1229_dyadic.cpp')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--export', type=Path, help='write the signed binary factors of the q² power')
    args = parser.parse_args()
    verify(args.backend, args.jobs, args.export)
