"""Enumerate every colliding five-term chart of a binary three-point pullback.

--outer accepts any binary mask with constant one and at least three terms.
Use --degree-1229 to test every candidate from a smaller irreducible seed.
The default checks the results against the independent Cartier automata using
the finite exception receipt in degrees 2 through 11. Requires NumPy,
python-flint and SymPy (shared primitives from the original automata checker).
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

from check_three_point_sparse_pullbacks import (
    RECEIPT, X, mask_polynomial, meeting_shifts, multiply_by_binomial, require,
)


def magnitudes(k, indices):
    """The explicit end-gap and polynomial bounds for this sign."""
    gap = min(j for j in indices if j)
    m = gap//(gap & -gap)
    all_divisible = all(j%m==0 for j in indices)
    q = 1<<k.bit_length()
    values = set()
    w = 1
    while w<=k:
        if m==1:
            values.add(w)
        limit = (2*k*k//m if all_divisible else q*(m*m-1))
        power = 2
        while power<=limit:
            if (power+1)%m==0:
                values.add(w*((power+1)//m))
            power *= 2
        w *= 2
    def passes_sections(a):
        # The smallest Q > k is one of the section tests valid for every index.
        rounding = 0 if a%2 else q-1
        return all(((j*a+rounding)//q).bit_count()<=2 for j in indices)

    return sorted(a for a in values if passes_sections(a))


def rotate(mask, shift, length):
    shift %= length
    return ((mask<<shift)&((1<<length)-1)) | (mask>>(length-shift))


def folded_shifts(indices, magnitude, length):
    """Reduction modulo X^length+1 can only decrease weight."""
    terms = []
    for i,j in indices:
        exponent = j*magnitude
        term = 1
        while exponent:
            bit = exponent & -exponent
            term ^= rotate(term,bit,length)
            exponent -= bit
        terms.append((i,term))
    allowed = set()
    for b in range(length):
        result = 0
        for i,term in terms:
            result ^= rotate(term,i*b,length)
        if result.bit_count()<=5:
            allowed.add(b)
    return allowed


def catalogue(outer):
    k = outer.bit_length()-1
    support = [i for i in range(k+1) if outer>>i&1]
    require(outer>0 and outer%2 and len(support)>=3,'expected an outer seed with constant one and at least three terms')
    charts = []
    dyadic_signs = []
    for sign in (1,-1):
        indices = [(i,i if sign==1 else k-i) for i in support]
        positive = [j for _,j in indices if j]
        if len(positive)==2 and all(j.bit_count()==1 for j in positive):
            dyadic_signs.append(sign)
        for magnitude in magnitudes(k,[j for _,j in indices]):
            first = folded_shifts(indices,magnitude,63)
            if not first:
                continue
            second = folded_shifts(indices,magnitude,127)
            if not second:
                continue
            a = sign*magnitude
            terms = [(i,multiply_by_binomial(1,j*magnitude)) for i,j in indices]
            for b in meeting_shifts(outer,a):
                if b%63 not in first or b%127 not in second:
                    continue
                value = 0
                for i,term in terms:
                    value ^= term<<(i*b)
                if value.bit_count()<=5:
                    # Every shift in meeting_shifts comes from an actual support intersection.
                    charts.append([a,b,hex(value)])
    return sorted(charts),dyadic_signs


def audit(row):
    mask,expected = row
    charts,dyadic = catalogue(int(mask,16))
    finite = [item for item in charts
              if abs(item[0]).bit_count()!=1 or (1 if item[0]>0 else -1) not in dyadic]
    require(finite==sorted(item[:3] for item in expected),'Cartier comparison failed for '+mask)
    return len(finite),len(charts)-len(finite)


def check_prime_degree_1229():
    n = 1229
    by_weight = {3: [], 5: []}
    for a in range(1,n):
        if a.bit_count()>2:
            continue
        value = (1<<n)^multiply_by_binomial(1,a)
        f = mask_polynomial(value)
        power = X
        for degree in range(1,45):
            power = power*power%f
            if (power+X).gcd(f).degree()>0:
                # The first nontrivial gcd gives the smallest irreducible factor degree.
                by_weight[value.bit_count()].append((degree,a))
                break
        else:
            raise ArithmeticError(f'no factor of degree at most 44 for A={a}')
    for weight,count,worst in ((3,11,(44,128)),(5,53,(35,1032))):
        rows = by_weight[weight]
        require(len(rows)==count and max(rows)==worst,'prime-degree small-factor census')
        print(f'{count} degree-{n} candidates of weight {weight}, all reducible, '
              f'largest least factor degree {worst[0]} at A={worst[1]}.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--outer',type=lambda s:int(s,0))
    mode.add_argument('--degree-1229',action='store_true')
    parser.add_argument('--jobs',type=int,default=1)
    args = parser.parse_args()
    if args.degree_1229:
        check_prime_degree_1229()
        return
    if args.outer is not None:
        charts,signs = catalogue(args.outer)
        print(json.dumps({'outer':hex(args.outer),'all_dyadic_signs':signs,'colliding_charts':charts}))
        return
    receipt = json.loads(Path(RECEIPT).read_text())['finite_exceptions']
    rows = [item for group in receipt.values() for item in group.items()]
    with ProcessPoolExecutor(args.jobs) as pool:
        counts = list(pool.map(audit,rows,chunksize=1))
    print(f'Checked {len(rows)} outer seeds, {sum(c[0] for c in counts)} finite exceptions '
          f'and {sum(c[1] for c in counts)} additional colliding charts within dyadic families.')


if __name__=='__main__':
    main()
