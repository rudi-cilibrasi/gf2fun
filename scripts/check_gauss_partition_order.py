"""Certify order bounds for binary Gauss periods and the twisted family."""
from math import gcd, isqrt

from flint import arb, ctx, nmod_poly

from check_twisted_correction import LOG_THREE, relation_basis
from check_twisted_cyclotomic_order import require


def check_small():
    """Enumerate the signed fractions of trace polynomials with separate budgets."""
    x = nmod_poly([0, 1], 2)
    d0, d1 = x*0, x
    traces = {}
    total = 0
    for t in range(1, 2*32**2+1):
        if t > 1 and t % 2:
            s = nmod_poly([int(d1[2*i+1]) for i in range(t//2+1)], 2)
            require(x*s*s == d1, "incorrect Dickson square")
            for j in range(3, t, 2):
                if t % j == 0:
                    s, rem = divmod(s, traces[j])
                    require(not rem, "incorrect cyclotomic division")
            traces[t] = s
        d0, d1 = d1, x*d1+d0
    for p in range(5, 38, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        m = (p-1)//2
        f = traces[p]
        if len({min(pow(2, i, p), p-pow(2, i, p)) for i in range(m)}) != m:
            continue
        require(f.degree() == m and f.factor()[1] == [(f, 1)], "wrong Gauss degree")
        powers = set()
        r = x
        while tuple(r) not in powers:
            powers.add(tuple(r))
            r = r*x % f
        products = [(0, 0, x**0)]
        for s in traces.values():
            d = s.degree()
            if 2*d >= m:
                continue
            require(tuple(s) in powers, "missing factor")
            inv = s.pow_mod((1 << m)-2, f)
            out = []
            for pos, neg, value in products:
                out.append((pos, neg, value))
                a = b = value
                for k in range(d, (m-1)//2+1, d):
                    a, b = a*s % f, b*inv % f
                    if 2*(pos+k) < m:
                        out.append((pos+k, neg, a))
                    if 2*(neg+k) < m:
                        out.append((pos, neg+k, b))
            products = out
        require(len({tuple(v) for _, _, v in products}) == len(products), "fraction collision")
        total += len(products)
    require(total == 4286, "small enumeration count")
    print(total, "distinct fractions counted over eligible conductors through 37")


def check_bins():
    # Density with a finite set of primes in the modified totient.
    primes = [p for p in range(3, 68, 2) if all(p % i for i in range(2, isqrt(p)+1))]
    density = arb(1)/2
    for p in primes:
        density *= 1+arb(1)/(p*(p-1))
    scale = arb(8927)/10000
    mean = entropy = arb(0)
    for i in range(1, 8001):
        t = arb(i*i)/4000000
        x = (-t).exp()
        cost = t*x/(1-x*x)
        h = 2*cost+((1+x)/(1-x)).log()
        require(cost < 1 and h < 18, "bin size")
        width = arb(2*i-1)/4000000
        mean += width*cost
        entropy += width*h
    mean *= density/scale
    entropy *= density/scale
    print("One sign", mean, "total entropy", entropy)
    r = 1 << 70
    error = arb((4*3**len(primes)+1)*8000*18)/r
    require(error < arb(1)/10**6 and mean < arb(8926)/10000 and
            entropy > arb(35698)/10000, "incorrect finite bounds")
    require(16*density/scale+(4*3**len(primes)+1)*arb(8000)/r < 13, "number of indices")
    delta = arb(1)/100000
    require(2*13*2 < r*delta**2/2, "Chebyshev margin")
    lower = entropy-error-2*delta-arb(2).log()/r
    require(lower > arb(35697)/10000*(1+arb(1)/r**2).sqrt(), "period bound")
    return arb(35697)/10000


def check_lattice(period):
    ln2, ln3 = arb(2).log(), arb(3).log()
    correction = (4*ln2*ln3/3).sqrt()
    require(correction < arb(100764)/100000, "hexagon bound")
    r = 1 << 70
    u = arb(165149)/100000*(2-arb(2)/r**2).sqrt()-ln2/r
    require((period-correction+u)/arb(2).sqrt() > arb(3463)/1000, "twisted bound")
    for k, index, limit, bound in ((141, 1, 94945, 3504), (191, 0, 57485, 3769)):
        p = 2**k+5
        m = (p-1)//2
        j = LOG_THREE[k]
        require(pow(2, j, p) == 3, "wrong logarithm")
        a, b = relation_basis(m, j)[index]
        require((a or b) and (a+j*b) % m == 0, "wrong lattice vector")
        height = max(abs(a*ln2), abs(b*ln3), abs(a*ln2+b*ln3))
        loss = height/arb(m).sqrt()
        require(loss < arb(limit)/100000, "height bound")
        claim = (period-loss+u)/arb(2).sqrt()
        require(claim > arb(bound)/1000, "special bound")
        print("k =", k, "vector", a, b, "loss", loss, "coefficient", claim)


def partial_product():
    delta = arb(1)
    for p in range(5, 5001, 2):
        if all(p % j for j in range(2, isqrt(p)+1)):
            delta *= 1+arb(1)/(p*(p-1))
    constant = arb.pi()/2*delta.sqrt()*(1+(arb(7)/3).sqrt())
    require(constant > arb(4184)/1000, "limiting coefficient")
    print("Partial product through 5000 gives", constant)


if __name__ == "__main__":
    ctx.prec = 96
    check_small()
    check_lattice(check_bins())
    partial_product()
