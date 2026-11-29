"""Check 24 exact integer-power intervals between six sparse roots and the two height-two norms.

Supply the executable built from check_1229_order_interval_relations.cpp
with C++17, OpenMP and NTL. The default uses two workers.
"""
import argparse
from collections import defaultdict
from itertools import product
import json
from math import gcd
import os
from pathlib import Path
import subprocess

from check_1229_seven_integer_relations import get_field
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def require(claim, explanation):
    if not claim:
        raise ArithmeticError(explanation)


def check_orientations(values, requested, field, period, radius):
    """Check every Frobenius target using the centered residue and field multiplication."""
    def center(v):
        return (v+period//2) % period - period//2

    def tag(x):
        return mask_of(x.truncate(17))

    for s, (x, lx) in values.items():
        step = x.pow_mod(period,field)
        inverse = step.xgcd(field)[1] % field
        powers = defaultdict(list)
        value = step.pow_mod(-radius % GROUP,field)
        for _ in range(2*radius+1):
            powers[tag(value)].append(value)
            value = value*step % field
        for t in [name for source,name in sorted(requested) if source==s]:
            y,ly = values[t]
            first_residue = center(ly*pow(lx,-1,period))
            initial = y*x.pow_mod(-first_residue % GROUP,field) % field
            residue, value = first_residue, initial
            for j in range(1229):
                require(value not in powers.get(tag(value),()),
                        f"short power from {s} to Frobenius {j} of {t}")
                new_residue = center(2*residue)
                carry = (2*residue-new_residue)//period
                require(carry in (-1,0,1), "incorrect modular carry")
                value = value*value % field
                if carry:
                    value = value*(step if carry == 1 else inverse) % field
                residue = new_residue
            require((value,residue)==(initial,first_residue), "Frobenius orbit failed to close")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    require(args.jobs>0, 'invalid worker count')
    archive = json.loads((DATA/'degree-1229-height-two-integer-transfers.json').read_text())
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    f, roots, logs, period = get_field()
    require(period==archive['projected_log_modulus']==bridge['modulus'], 'inconsistent log modulus')
    names = ('Product','Seroussi','77-646-861','166-249-332','332-726-1089','136-683-819')
    values = dict(zip(names,zip(roots[1:],logs[1:]),strict=True))
    projected = roots[0].pow_mod(GROUP//period,f)
    for r in bridge['elements']:
        if r['name'] in ('W0','quartic'):
            x, e = polynomial(int(r['power_basis_hex'],16)), int(r['logarithm'])
            require(x.pow_mod(GROUP//period,f)==projected.pow_mod(e,f), 'wrong height-two logarithm')
            values[r['name']] = x,e
    require(all(gcd(e,period)==1 for _,e in values.values()), 'noninvertible projected logarithm')
    requested = {(s,t) for n,b in product(names,('W0','quartic')) for s,t in ((n,b),(b,n))}
    require(len(archive['rows'])==24 and {(s,t) for s,t,_,_ in archive['rows']}==requested,
            'missing direction or target')
    bits = archive['baby_bits'], archive['giant_bits']
    require(bits==(25,25), 'incorrect interval dimensions')
    baby, giant = (1<<b for b in bits)
    env = dict(os.environ,OMP_NUM_THREADS=str(args.jobs))
    backend = args.backend.resolve()

    def search(base,target,bits):
        return subprocess.run([backend,*map(str,bits),'log'],input=' '.join(
            str(mask_of(v)) for v in (f,base,target))+'\n', text=True,
            capture_output=True,check=True,env=env).stdout.splitlines()

    # Both endpoints of the centered log interval are inclusive.
    g = roots[0].pow_mod(period,f)
    for i in (-(1<<19),(1<<19)-1):
        report = search(g,g.pow_mod(i%GROUP,f),(10,10))
        require(len(report)==2 and report[0].endswith(', 1 field matches.')
                and report[1]==f'centered logarithm {i}', 'failed planted endpoint')
    bounds = []
    for s,t,residue,bloom in archive['rows']:
        a,la = values[s]
        b,lb = values[t]
        require((residue*la-lb)%period==0 and 2*abs(residue)<period, 'incorrect centered residue')
        base = a.pow_mod(period,f)
        target = b*a.pow_mod(-residue%GROUP,f)%f
        # The projection forces the exponent to be residue + period*u. The centered search
        # covers -baby*giant/2 through baby*giant/2-1, inclusive.
        result = search(base,target,bits)
        expected = (f'{baby} baby interval, {baby} retained baby steps, {giant} giant steps, '
                    f'{bloom} Bloom positives, 0 equal fingerprints, 0 field matches.')
        require(result==[expected], f'incorrect interval result for {s} to {t}: {result}')
        bounds.append(period*(baby*giant//2)+residue-1)
    require(min(bounds)==archive['absolute_bound'] and min(bounds)>2**152, 'uniform bound')
    print(f'All 24 fixed-orientation directions passed through |a| <= {min(bounds)}.', flush=True)
    radius = archive['orientation_radius']
    require(radius == 4096 and archive['orientation_bound'] == period*radius + period//2,
            'incorrect all-orientation bound')
    check_orientations(values,requested,f,period,radius)
    print(f"All 24 times 1229 orientations passed through |a| <= {archive['orientation_bound']}.")


if __name__ == '__main__':
    main()
