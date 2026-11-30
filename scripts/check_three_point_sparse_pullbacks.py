"""Classify five-term pullbacks under X^b(1+X)^a for primitive or irreducible outer seeds.

The finite Cartier automata accept arbitrarily long exponent pairs. Requires NumPy,
python-flint 0.9.0 and SymPy. Use --outer 0xb for one outer polynomial.
"""
import argparse
from collections import deque
from functools import cache, reduce
from itertools import permutations
import json
from math import gcd, prod
from operator import xor
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_mod_poly_ctx
from sympy import factorint

R = fmpz_mod_poly_ctx(2)
X = R([0,1])
RECEIPT = Path(__file__).resolve().parents[1]/'data/three-point-sparse-pullbacks.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mask_polynomial(mask):
    return R([(mask>>i)&1 for i in range(mask.bit_length())])


def mask_of(f):
    return sum(int(z)<<i for i,z in enumerate(f))


def pullback(outer, a, b):
    """Numerator of M(X^b (1+X)^a), after clearing the denominator."""
    A = X**max(b,0)*(1+X)**max(a,0)
    D = X**max(-b,0)*(1+X)**max(-a,0)
    k = outer.bit_length()-1
    return sum((A**i*D**(k-i) for i in range(k+1) if outer>>i&1),R.zero())


@cache
def prime_divisors(z):
    factors = factorint(z)
    require(prod(p**e for p,e in factors.items())==z and all(fmpz(p).is_prime() for p in factors),
            'incomplete order factorization')
    return tuple(factors)


def order_index(f):
    if not f.is_irreducible():
        return 0
    group = (1<<f.degree())-1
    order = group
    for p in prime_divisors(group):
        while order%p==0 and X.pow_mod(order//p,f).is_one():
            order //= p
    return group//order


@cache
def cartier(mask, parity):
    return sum(((mask>>j)&1)<<(j//2) for j in range(parity,mask.bit_length(),2))


@cache
def multiply_by_binomial(mask, exponent):
    for j in range(exponent.bit_length()):
        if exponent>>j&1:
            mask ^= mask<<(1<<j)
    return mask


def weight_machine(outer, mixed):
    support = [i for i in range(outer.bit_length()) if outer>>i&1]
    k = support[-1]
    u = support
    v = [k-i if mixed else i for i in support]
    start = (1,)*len(support)
    labels, addresses = [start], {start:0}
    children = []
    for state in labels:
        row = []
        for digit in range(4):
            coeffs = [multiply_by_binomial(h,(digit>>1)*j)<<((digit&1)*i)
                      for h,i,j in zip(state,u,v,strict=True)]
            pair = []
            for parity in (0,1):
                target = tuple(cartier(h,parity) for h in coeffs)
                require(all(h.bit_length()<=1+i+j for h,i,j in zip(target,u,v,strict=True)),
                        'coefficient degree bound')
                if target not in addresses:
                    addresses[target] = len(labels)
                    labels.append(target)
                pair.append(addresses[target])
            row.append(pair)
        children.append(row)
    transition = np.asarray(children,dtype=np.int32)
    initial = bytes(min(6,reduce(xor,state).bit_count()) for state in labels)
    vectors, addresses = [initial], {initial:0}
    edges = []
    for value in vectors:
        w = np.frombuffer(value,dtype=np.uint8)
        next_vectors = np.minimum(6,w[transition[:,:,0]]+w[transition[:,:,1]]).T
        row = []
        for v0 in next_vectors:
            target = v0.tobytes()
            if target not in addresses:
                addresses[target] = len(vectors)
                vectors.append(target)
            row.append(addresses[target])
        edges.append(row)
    return edges,[v[0] for v in vectors]


class InfiniteExceptions(Exception):
    """The accepted language contains arbitrary-length canonical digit words."""


def finite_exceptions(outer, mixed, unrestricted_dyadic):
    """Accept a,b positive and not both even. Omit explained infinite digit families."""
    edges, weights = weight_machine(outer,mixed)
    start = (0,0,False)
    queue = deque([start])
    seen = {start}
    outgoing, reverse, endings = {}, {}, {}
    while queue:
        state = queue.popleft()
        j, acount, has_b = state
        outgoing[state] = []
        for d, next_j in enumerate(edges[j]):
            count = min(2,acount+(d>>1))
            present = has_b or bool(d&1)
            target = (next_j,count,present)
            if target not in seen:
                seen.add(target)
                queue.append(target)
            outgoing[state].append((d,target))
            reverse.setdefault(target,[]).append(state)
            if count and present and d and weights[next_j]<=5 and (count==2 or not unrestricted_dyadic):
                endings.setdefault(state,set()).add(d)
    live = set(endings)
    queue = deque(live)
    while queue:
        for prev in reverse.get(queue.popleft(),[]):
            if prev not in live:
                live.add(prev)
                queue.append(prev)
    result = []

    def traverse(state, a, b, history):
        if state in history:
            raise InfiniteExceptions('infinitely many accepted exponent pairs beyond the listed dyadic families')
        for d,target in outgoing[state]:
            aa, bb = 2*a+(d>>1), 2*b+(d&1)
            if d in endings.get(state,()):
                result.append((aa,bb))
            if target in live and (a or b or d):
                traverse(target,aa,bb,history|{state})

    if start in live:
        traverse(start,0,0,set())
    return sorted(result)


def quadratic_rules(a,b):
    if not (a%2 or b%2):
        return False
    if a<0:
        a,b = -a,-b
    return not a or a.bit_count()==1 or (a==3 and -4<=b<=1)


def eligible_taps(outer, mixed, bound):
    """Necessary positive |a| values from the end gap and the support collision."""
    k = outer.bit_length()-1
    support = [i for i in range(k+1) if outer>>i&1]
    gap = k-support[-2] if mixed else support[1]
    odd_gap = gap//(gap & -gap)
    dyadic = outer==7 or (outer==0x19 if mixed else outer==0x13)
    values = set()
    shift = 1
    while shift<=bound and (shift<=k or dyadic):
        if odd_gap==1:
            values.add(shift)
        if shift<=k:
            power = 2
            while shift*(power+1)<=bound*odd_gap:
                if (power+1)%odd_gap==0:
                    values.add(shift*((power+1)//odd_gap))
                power *= 2
        shift *= 2
    return sorted(values)


def collision_candidates(outer, a):
    """Candidate positive b. None denotes the exceptional family for this signed a."""
    magnitude = abs(a)
    if magnitude not in eligible_taps(outer,a<0,magnitude):
        return []
    if magnitude.bit_count()==1 and (outer==7 or outer==(0x13 if a>0 else 0x19)):
        return None
    return meeting_shifts(outer,a)


def meeting_shifts(outer, a):
    """Necessary positive shifts when two summands meet and weight is at most five."""
    k = outer.bit_length()-1
    magnitude = abs(a)
    supports = {}
    for i in range(k+1):
        if not outer>>i&1:
            continue
        mask = magnitude*(i if a>0 else k-i)
        # Enumerate binary submasks without building a polynomial of degree k*|a|.
        offsets = [0]
        while mask:
            bit = mask & -mask
            offsets += [t+bit for t in offsets]
            mask -= bit
        supports[i] = offsets
    largest = max(supports,key=lambda i:len(supports[i]))
    selected = [largest] if len(supports[largest])>=6 else supports
    candidates = set()
    for i in selected:
        for j,offsets in supports.items():
            if j==i:
                continue
            for t in supports[i][:6]:
                for offset in offsets:
                    b,rem = divmod(offset-t,i-j)
                    if not rem and b>0 and (a%2 or b%2) and max(b,abs(a+b))<=k*magnitude:
                        candidates.add(b)
    return sorted(candidates)


def quadratic_examples():
    for a in range(-45,46):
        for b in range(-45,46):
            if (a%2 or b%2) and (a or b):
                require((mask_of(pullback(7,a,b)).bit_count()<=5)==quadratic_rules(a,b),'quadratic weight criterion')
    rows = {}
    for d in range(1,6):
        for a in range(1+d//2):
            triple = (a,d-a,-d)
            if not any(i%2 for i in triple):
                continue
            group = {}
            for b,j,_ in permutations(triple):
                poly = pullback(7,j,b)
                mask = mask_of(poly)
                index = order_index(poly)
                group[hex(mask)] = [mask.bit_count(),index]
                if index:
                    check_projective_tests(7,poly,j,b)
            rows[','.join(map(str,triple))] = dict(sorted(group.items()))
    return rows


def power_order(a, f):
    z = (1<<f.degree())-1
    for p in prime_divisors(z):
        while z%p==0 and a.pow_mod(z//p,f).is_one():
            z //= p
    return z


def check_projective_tests(outer, f, a, b):
    k = outer.bit_length()-1
    G = (1<<f.degree())-1
    q1 = (1<<k)-1
    coprime = G
    while (common:=gcd(coprime,q1))!=1:
        coprime //= common
    if gcd(a,coprime)!=1:
        return
    z = X.pow_mod(b%G,f)*(1+X).pow_mod(a%G,f)%f
    require(mask_polynomial(outer)(z)%f==0,'outer root')
    def scalar(v):
        return z if v>0 else R.one() if v<0 else 1+z
    norms = [scalar(v) for v in (b,a,-a-b)]
    elements = [X,1+X,X*(1+X).pow_mod(G-1,f)%f]
    powers = [1,b,a+b]
    divisors = [(0,2),(1,2),(0,1)]
    T = gcd(coprime,power_order(X,f))
    for v, exp, (s,t) in zip(elements,powers,divisors,strict=True):
        nrm = norms[s]*norms[t].pow_mod(G-1,f)%f
        require(v.pow_mod(G//q1,f)==nrm,'relative norm')
        order = power_order(v,f)
        require(gcd(order,coprime)==T//gcd(T,exp) and
                (order==G)==(T==coprime and gcd(exp,coprime)==1 and power_order(nrm,f)==q1),
                'projective order test')


def audit(outer):
    k = outer.bit_length()-1
    require(k>=2 and mask_polynomial(outer).is_irreducible(),'outer must be irreducible of degree at least two')
    rows = []
    for mixed in (False,True):
        # On these three supports every dyadic a gives at most five terms directly.
        dyadic = outer==7 or (outer==0x13 and not mixed) or (outer==0x19 and mixed)
        result = finite_exceptions(outer,mixed,dyadic)
        check = set(result)
        eligible = set(eligible_taps(outer,mixed,max((a for a,b in result),default=0)))
        for a in range(1,14):
            for b in range(1,15):
                if (a%2 or b%2) and not (dyadic and a.bit_count()==1):
                    w = mask_of(pullback(outer,-a if mixed else a,b)).bit_count()
                    require(((a,b) in check)==(w<=5),'direct bounded comparison')
        for a,b in result:
            i = -a if mixed else a
            require(a in eligible and max(b,abs(i+b))<=k*a,'tap collision or end-gap bound')
            shifts = collision_candidates(outer,i)
            require(shifts is not None and b in shifts,'six-tap collision candidates')
            f = pullback(outer,i,b)
            mask = mask_of(f)
            require(mask.bit_count() in (3,5) and f.degree()==k*(max(a,b) if mixed else a+b),'incorrect finite row')
            index = order_index(f)
            if index:
                check_projective_tests(outer,f,i,b)
            rows.append([i,b,hex(mask),index])
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--outer',type=lambda s:int(s,0))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--tap-bound',type=int,help='list necessary |a| values through this bound for one outer seed')
    mode.add_argument('--collision-tap',type=int,help='list candidate positive b for one fixed signed a')
    args = ap.parse_args()
    if args.collision_tap is not None:
        if not args.outer or args.outer<4 or not args.collision_tap or not mask_polynomial(args.outer).is_irreducible():
            ap.error('--collision-tap requires a nonzero tap and an irreducible --outer seed of degree at least two')
        shifts = collision_candidates(args.outer,args.collision_tap)
        print(json.dumps({'all_separable_positive_b':True} if shifts is None else {'candidate_b':shifts}))
        return
    if args.tap_bound is not None:
        if not args.outer or args.outer<4 or args.tap_bound<1 or not mask_polynomial(args.outer).is_irreducible():
            ap.error('--tap-bound requires a positive bound and an irreducible --outer seed of degree at least two')
        print(json.dumps({key:eligible_taps(args.outer,mixed,args.tap_bound)
                          for key,mixed in [('positive',False),('negative',True)]}))
        return
    if args.outer:
        try:
            print(json.dumps(audit(args.outer)))
        except InfiniteExceptions as exc:
            print(exc)
        return
    rec = json.loads(RECEIPT.read_text())
    require(quadratic_examples()==rec['quadratic_projective_orbits'],'quadratic projective orbit classification')
    for k in range(2,12):
        group = {hex(m):audit(m) for m in range((1<<k)+1,1<<(k+1),2) if mask_polynomial(m).is_irreducible()}
        require(group==rec['finite_exceptions'][str(k)],'incorrect exception table for degree '+str(k))
        values = [r for rows in group.values() for r in rows if int(r[2],16).bit_length()-1>k]
        primitive = sum(r[3]==1 for r in values)
        irreducible = sum(r[3]>0 for r in values)
        degree = max((int(r[2],16).bit_length()-1 for r in values),default=0)
        print(f'Outer degree {k} with relative degree above one gives {len(values)} exceptional rows, '
              f'{irreducible} irreducibles, {primitive} primitive rows and maximum degree {degree}.',flush=True)


if __name__=='__main__':
    main()
