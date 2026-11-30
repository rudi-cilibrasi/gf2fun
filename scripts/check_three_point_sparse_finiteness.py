"""Check the binary graph obstruction and coefficient sections in the finiteness proof.

Pure Python 3. Pass no arguments. Laurent polynomials are represented by their
sets of exponents. The section checks compare with direct univariate expansion.
"""
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor


def require(ok,message):
    if not ok:
        raise ArithmeticError(message)


def times(left,right):
    product = set()
    for i in left:
        product.symmetric_difference_update(i+j for j in right)
    return product


def binary_powers(terms,degree):
    out = [{0}]
    for _ in range(degree):
        out.append(times(out[-1],terms))
    return out


def binary_rank(rows):
    pivots = {}
    for value in rows:
        while value and value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return len(pivots)


def graph_types():
    types = Counter()
    for mask in range(1,1<<9):
        rows = [(mask>>(3*i))&7 for i in range(3)]
        if (mask.bit_count()<=6 and all(r.bit_count()%2==0 for r in rows)
                and reduce(xor,rows)==0):
            types[(mask.bit_count(),binary_rank(rows))] += 1
    require(types=={(4,1):9,(6,2):6},'even bipartite graphs on three rows and columns')
    return types


def tensor_check():
    inner = [set(p) for w in (2,4) for p in combinations(range(-2,3),w)]
    tensors = 0
    minimum = None
    for u in inner:
        ups = binary_powers(u,8)
        for v in inner:
            vps = binary_powers(v,8)
            layers = [{(x,y) for x in up for y in vp} for up,vp in zip(ups,vps)]
            for length in (2,3,4):
                for exponents in combinations(range(1,9),length):
                    h = set()
                    for i in exponents:
                        h.symmetric_difference_update(layers[i])
                    rows = {}
                    for x,y in h:
                        rows[x] = rows.get(x,0)^(1<<(y+16))
                    require(binary_rank(rows.values())==length,'coefficient tensor rank')
                    h.symmetric_difference_update({(0,0)})
                    weight = len(h)
                    require(weight>=7 and weight%2,'Laurent weight obstruction')
                    minimum = weight if minimum is None else min(minimum,weight)
                    tensors += 1
    require(minimum==7,'sharpness example')
    return tensors


def expand(power):
    mask = 1
    while power:
        bit = power & -power
        mask ^= mask<<bit
        power -= bit
    return mask


def section(poly,parity):
    return sum(((poly>>j)&1)<<(j//2) for j in range(parity,poly.bit_length(),2))


def tracked_zero(support,relative,a,b,exponents):
    # Read the final low digits backwards through all Cartier branches. At
    # termination each reachable tuple must have zero sum at exponent zero.
    states = {(1,)*(len(support)+len(exponents))}
    while a or b or any(exponents):
        factors = [expand(j*(a&1))<<(i*(b&1)) for i,j in zip(support,relative)]
        factors += [1<<(v&1) for v in exponents]
        next_states = set()
        for state in states:
            local = [reduce(xor,(p<<d for d in range(f.bit_length()) if f>>d&1),0)
                     for p,f in zip(state,factors)]
            for parity in (0,1):
                new = tuple(section(p,parity) for p in local)
                require(all(c.bit_length()<=i+j+1 for c,i,j in zip(new,support,relative))
                        and all(c.bit_length()<=2 for c in new[len(support):]),'section degree cap')
                next_states.add(new)
        states = next_states
        a >>= 1
        b >>= 1
        exponents = [e>>1 for e in exponents]
    return all(reduce(xor,state)==0 for state in states)


def section_check():
    tests = 0
    positives = 0
    for mask in (7,0xb,0x13,0x19,0x33,0x7f):
        k = mask.bit_length()-1
        support = [i for i in range(k+1) if mask>>i&1]
        for mixed in (False,True):
            relative = [k-i if mixed else i for i in support]
            for a in range(1,9):
                for b in range(1,9):
                    if not (a%2 or b%2):
                        continue
                    direct = reduce(xor,(expand(j*a)<<(i*b) for i,j in zip(support,relative)))
                    taps = [i for i in range(direct.bit_length()) if direct>>i&1]
                    supplied = taps[:5]
                    for output in (supplied,[e+1 for e in supplied]):
                        good = tracked_zero(support,relative,a,b,output)
                        require(good==(taps==output),'tracked monomial exponent equality')
                        positives += good
                        tests += 1
    require(0<positives<tests,'both labeled outcomes')
    return tests,positives


def binomial_check():
    for k in range(1,16):
        for a in range(1,32):
            body = expand(k*a)
            for b in range(1,33):
                for result in (1^(body<<(k*b)),body^(1<<(k*b))):
                    require((result.bit_count()<=5)==((k*a).bit_count()<=2),
                            'binomial weight criterion')


if __name__=='__main__':
    print('Even graphs by (edge count, binary rank)',dict(graph_types()))
    print('Laurent substitutions of weight at least seven',tensor_check())
    print('Binary coefficient-section comparisons and true identities',section_check())
    binomial_check()
    print('Both signs of the binomial boundary passed')
