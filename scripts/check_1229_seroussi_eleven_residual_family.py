"""Check the separated family of actual-root residual products in the degree-eleven branch.

With --logs, use the --export-logs output of check_1229_seroussi_eleven_circle_logs.py.
Otherwise regenerate its 9,422 logarithms from the archived scalar tables.
"""
import argparse
from bisect import bisect_right
from hashlib import sha256
from pathlib import Path

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_eleven_circle_logs import logarithms
from check_1229_seroussi_large_places import Q
from check_degree_1229 import COFACTOR, PRIMES


def groups(weights, width):
    """Choose disjoint signed subsets whose positive representatives more than span the interval."""
    work = []
    for i, w in enumerate(weights, 1):
        if w > COFACTOR//2:
            work.append((COFACTOR-w,(-i,)))
        else:
            work.append((w,(i,)))
    cap = COFACTOR//2
    selected = []
    while work:
        work.sort()
        sizes = [v for v,_ in work]
        taken = set()
        while (j := bisect_right(sizes,cap)-1) >= 0 and sizes[j] > width:
            selected.append(work[j])
            taken.add(j)
            cap = sizes[j]//2
        rest = [pair for i,pair in enumerate(work) if i not in taken]
        work = []
        for (x,left),(y,right) in zip(rest[::2],rest[1::2]):
            work.append((y-x,right+tuple(-i for i in left)))
    leaves = [abs(i) for _,v in selected for i in v]
    require(len(set(leaves))==len(leaves),'a quartic occurs in two switches')
    span = width
    for value,v in reversed(selected):
        direct = sum(weights[abs(i)-1]*(1 if i>0 else -1) for i in v)
        require(direct%COFACTOR==value and value>span,'incorrect or overlapping subset intervals')
        span += value
    require(span<COFACTOR,'subset intervals wrap around the cofactor modulus')
    return selected


def run(args):
    circles = read_data('seroussi-eleven-circle-logs.json.gz')
    rows = circles['rows']
    if args.logs:
        records = [tuple(map(int,line.split())) for line in args.logs.read_text().splitlines()]
        require([(r[0],r[1]) for r in records]==[(r[0],r[1]) for r in rows],'incorrect quartic order')
        logs = [r[2] for r in records]
    else:
        logs = logarithms(rows)
    require(sha256(b''.join(e.to_bytes(118,'little') for e in logs)).hexdigest()==circles['logs_sha256'],
            'incorrect quartic logs')
    folds = read_data('seroussi-eleven-siblings.json')
    by_degree = {int(d):{int(w):count for w,count in values[1].items()}
                 for d,values in folds['counts'].items()}
    low = sum(w*n for w,n in by_degree[3].items() if w<0)
    high = low
    for w,n in sorted((abs(w),n) for w,n in by_degree[3].items()):
        require(w<=high-low+1,'gap in cubic subset interval')
        high += w*n
    require(list(by_degree[4])==[1],'unexpected quartic multiplicities')
    # The extreme six offsets may have gaps. For each residue mod 3,
    # adjacent allowed quartic counts differ by 3 and the cubic intervals overlap.
    blocks = []
    for j in range(3):
        last = j+3*((by_degree[4][1]-j)//3)
        blocks.append((3*low+4*j,3*high+4*last))
    lo,hi = 3*low+6,3*high+4*by_degree[4][1]-6
    require(high-low>=3 and all(a<=lo+(a-lo)%3 and b>=hi-(hi-a)%3 for a,b in blocks),
            'incomplete contiguous fold interval')
    width = hi-lo
    weights = [2*Q*row[1]*e%COFACTOR for row,e in zip(rows,logs,strict=True)]
    selected = groups(weights,width)
    # Every unknown prime exceeds the interval; at most 13 divide C.
    # The previous small-factor floor is also stronger than the elementary
    # interval condition checked here by a single product gcd.
    from math import gcd, prod
    product = 1
    for start in range(1,width+1,128):
        product = product*prod(range(start,min(start+128,width+1)))%COFACTOR
    require(gcd(product,COFACTOR)==1,'cofactor has a small divisor')
    families = 1 << len(selected)
    missed = 13+sum(width//p+1 for p in PRIMES)
    print('Contiguous fold interval',lo,hi,'length',width+1)
    print('Independent switches',len(selected),'disjoint quartics',sum(len(v) for _,v in selected))
    print('Distinct residual products',families*(width+1))
    print('Primitive residual lower bound',families*(width+1-missed),'at most',missed,'failures per interval')
    require((lo,hi,len(selected),sum(len(v) for _,v in selected),missed)==(-33786,810552,58,1942,57),
            'different interval or group counts')
    print('Simultaneous lower bound for the six elements',families*(width+1-6*missed))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs',type=Path)
    run(parser.parse_args())
