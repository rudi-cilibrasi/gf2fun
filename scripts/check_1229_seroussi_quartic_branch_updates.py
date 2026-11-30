"""Replay the 43 cubic and seven quartic orders and their three shift-540 multipliers.

Build the NTL backend from check_1229_height_two_norm_bank.cpp with -lntl -lgmp.
The archived individual logarithms originate from the complete repaired pencil.
"""
import argparse
from collections import Counter
from math import gcd, prod
from pathlib import Path

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import native_checks
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import read_model
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial


def test(backend):
    rec = read_data('seroussi-quartic-branch-updates.json')
    old = read_data('seroussi-degree-ten.json.gz')
    cubics = read_data('seroussi-septic-compact-circles.json.gz')
    quartics = read_data('seroussi-quartic-compacts.json')
    expected = {int(r['mask'],16):('septic',r['weight'],int(r['coordinate'],16)) for r in cubics}
    expected.update({int(r['mask'],16):(r['branch'],r['multiplicity'],None) for r in quartics})
    previous = {int(r[1],16) for r in old['quartics']+old['septic']['rows']}
    require(len(previous)==217 and len(expected)==50 and previous.isdisjoint(expected),
            'duplicate or previously absorbed branch factors')
    field, anchor = binary_field()
    factors = {'septic':polynomial(1),'degree_ten':polynomial(1)}
    exponents = dict.fromkeys(factors,0)
    selected = {}
    counts = Counter()
    for row in rec['rows']:
        mask = int(row['mask'],16)
        coord, e = int(row['coordinate'],16),int(row['log'])
        branch, weight, check = expected.pop(mask)
        require(check is None or check==coord,'inconsistent archived cubic coordinate')
        value = polynomial(coord)
        require(0<=e<COFACTOR and value.pow_mod(KNOWN,field)==anchor.pow_mod(KNOWN*e,field),
                'incorrect projected log')
        index = gcd(e,COFACTOR)*prod(p for p in PRIMES if value.pow_mod(GROUP//p,field)==1)
        require(index==row['index'],'incorrect group index')
        selected[mask] = coord,e
        counts[index] += 1
        factors[branch] = factors[branch]*value.pow_mod(weight%GROUP,field)%field
        exponents[branch] += weight*e
    require(not expected,'missing branch factors')
    model, *_ = read_model()
    native_checks(backend,model,selected)
    print('Exact group index counts for the 50 norms',dict(counts))
    baselines = {'septic':('septic_coordinate','septic_exponent'),
                 'degree_ten':('known_coordinate','known_exponent'),
                 'whole':('whole_coordinate','whole_exponent')}
    factors['whole'] = factors['septic']*factors['degree_ten'].xgcd(field)[1]%field
    exponents['whole'] = exponents['septic']-exponents['degree_ten']
    for name,(c,k) in baselines.items():
        baseline = old if name=='degree_ten' else old['septic']
        z = polynomial(int(baseline[c],16))*factors[name]%field
        e = (int(baseline[k])+exponents[name])%COFACTOR
        require(z.pow_mod(KNOWN,field)==anchor.pow_mod(KNOWN*e,field),'incorrect updated multiplier')
        index = gcd(e,COFACTOR)*prod(p for p in PRIMES if z.pow_mod(GROUP//p,field)==1)
        recorded = rec['multipliers'][name]
        require(z==polynomial(int(recorded['coordinate'],16)) and e==int(recorded['log'])
                and index==recorded['index'],'incorrect multiplier receipt')
        print(name,'updated group index',index)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('norm_backend',type=Path)
    test(parser.parse_args().norm_backend)
