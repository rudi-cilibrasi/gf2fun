"""Check primitive trace-zero cubic counts, the all-degree cutoff, and the degree-1229 weight bound."""
from collections import Counter
from fractions import Fraction
import json
from math import comb, gcd, isqrt, prod

from flint import fmpz, fq_default_ctx

from check_degree_1229 import COFACTOR, KNOWN, PRIMES
from check_factor_base import DATA


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def distinct_prime_bound(value, floor):
    count = 0
    while value >= floor:
        value //= floor
        count += 1
    return count


def trial_bound(value, primes):
    count = 0
    for p in primes:
        if value == 1:
            break
        if value % p == 0:
            count += 1
            while value % p == 0:
                value //= p
    return count + distinct_prime_bound(value, 65536)


def all_degree_bound():
    candidates = bytearray([1])*65536
    candidates[:2] = bytes(2)
    for p in range(2, 256):
        if candidates[p]:
            candidates[p*p::p] = bytes(len(candidates[p*p::p]))
    primes = [i for i in range(3, len(candidates)) if candidates[i]]
    require(sum(p < 256 for p in primes) == 53, "incorrect small-prime count")
    exceptional = []
    for n in range(1, 449, 2):
        q = 1 << n
        a = trial_bound(q-1, primes)
        b = trial_bound(q*q+q+1, primes)
        error = 3*((1 << a)-1)*(1 << b) + (1 << b)-1
        if (q+1)**2 <= q*error**2:
            exceptional.append(n)
    require(exceptional == [3, 5, 7], "incorrect exceptional degrees")
    return exceptional


def field_counts(n):
    """Enumerate trace-zero projective lines and every prescribed nonzero subtrace."""
    q = 1 << n
    N = q*q+q+1
    G = q**3-1
    field = fq_default_ctx(2, 3*n, 'x')
    factors = [int(p) for p, _ in fmpz(G).factor()]
    for mask in range(2, G+1):
        generator = field([(mask >> j) & 1 for j in range(mask.bit_length())])
        if all(generator**(G//p) != 1 for p in factors):
            break
    else:
        raise ArithmeticError("no generator")
    e = generator + generator**q
    f = e**q
    base = generator**N
    logs = {base**j: j for j in range(q-1)}
    normalized = []
    for y in [e] + [f+e*t for t in [field(0), *logs]]:
        y1, y2 = y**q, y**(q*q)
        require(y+y1+y2 == 0, "incorrect trace-zero line")
        h = y*y1+y1*y2+y2*y
        require(h in logs, "zero subtrace")
        z = y / (h**(q//2))
        norm = z**N
        require(z**3+z == norm and (z+1)**N == norm, "incorrect normalized cubic")
        relative = all(z**(G//p) != 1 for p in factors if N % p == 0)
        primitive = relative and gcd(logs[norm],q-1)==1
        require(primitive == all(z**(G//p) != 1 for p in factors), "wrong full-order test")
        require(all((z+1)**(G//p) != 1 for p in factors) == primitive,
                "wrong translated order")
        normalized.append((logs[norm], relative))
    require(len(normalized)==q+1, "wrong projective line size")
    counts = [sum(rel and gcd(log+3*j,q-1)==1 for log,rel in normalized)
              for j in range(q-1)]
    require(min(counts)>0 and all(c%3==0 for c in counts), "missing prescribed subtrace")
    return sum(rel for _,rel in normalized)//3, counts[0]//3, min(counts)//3


def exact_densities():
    q = 1 << 1229
    N = q*q+q+1
    rel = json.loads((DATA/'degree-1229-weighted-cubic-fibres.json').read_text())['relative_primes']
    residual = N//prod(rel)
    base_floor = 306915609028624514345
    rel_floor = 506737421451265
    require(KNOWN*COFACTOR == q-1 and residual*prod(rel)==N, "incorrect factor products")
    a = distinct_prime_bound(COFACTOR, base_floor)
    b = distinct_prime_bound(residual, rel_floor)
    require((a,b)==(13,43), "wrong residual prime bounds")
    root_q = isqrt(q)+1
    intervals = []
    for primes, missed, error in [
        (rel, Fraction(b,rel_floor), ((1<<50)-1)*root_q),
        ([*rel,*PRIMES], Fraction(b,rel_floor)+Fraction(a,base_floor), 3*((1<<67)-1)*root_q),
    ]:
        high = prod(Fraction(p-1,p) for p in primes)
        low = high*(1-missed)
        intervals.append((low*Fraction(q+1-error,3*q),high*Fraction(q+1+error,3*q)))
    for (lo,hi),(left,right) in zip(intervals,
            [('0.28571395364829','0.28571395364833'),('0.28570008711981','0.28570008711985')]):
        require(Fraction(left)<lo<hi<Fraction(right), "density interval differs")
    return 1-sum(Fraction(1,p) for p in [*rel,*PRIMES])-Fraction(a,base_floor)-Fraction(b,rel_floor)


def krawtchouk(n, i, degree):
    values = [1]
    previous = 0
    for j in range(degree):
        num = (n-2*i)*values[-1]-(n-j+1)*previous
        previous = values[-1]
        value, remainder = divmod(num,j+1)
        require(not remainder, "invalid Krawtchouk recurrence")
        values.append(value)
    return values


def binary_remainder(value, modulus):
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length()-modulus.bit_length())
    return value


def unit_completions(length):
    """Bound every coset's admissible completions, separately at each weight."""
    factors = [0b111, 0b1011, 0b1101]
    modulus = 1
    for f in factors:
        product = 0
        for j in range(f.bit_length()):
            if (f>>j)&1:
                product ^= modulus<<j
        modulus = product
    width = 1 << (modulus.bit_length()-1)
    powers = [binary_remainder(1<<j,modulus) for j in range(length)]
    units = [int(all(binary_remainder(i,f) for f in factors)) for i in range(width)]
    coefficients = units[:]
    step = 1
    while step < width:
        for base in range(0,width,2*step):
            for k in range(base,base+step):
                a,b = coefficients[k],coefficients[k+step]
                coefficients[k],coefficients[k+step] = a+b,a-b
        step *= 2
    mass = Counter()
    for mask, coefficient in enumerate(coefficients):
        weight = sum((mask&v).bit_count()%2 for v in powers)
        mass[weight] += abs(coefficient)
    upper = [0]*(length+1)
    for wt, coefficient in mass.items():
        for k, value in enumerate(krawtchouk(length,wt,length)):
            upper[k] += coefficient*abs(value)
    return [min(comb(length,k),v//width) for k,v in enumerate(upper)]


def functional_weight_counts(length, degree):
    """Upper cumulative counts of nonzero functionals with min(weight,length-weight) <= t."""
    blocks = length // degree
    population = (1 << degree)-1
    binomial_prefix = [sum(comb(degree,j) for j in range(u+1)) for u in range(degree+1)]
    counts = []
    previous = 0
    for t in range(length//2+1):
        bound = population
        if t < length//(degree+1):
            bound = 0
        else:
            for u in range(t//blocks,degree+1):
                required = blocks-t//(u+1)
                # Each block is bijective on the e-bit functionals. The all-zero
                # vector is excluded from the low tail and absent from the high tail.
                count = blocks*(2*binomial_prefix[u]-1)//required
                bound = min(bound,count)
        require(bound >= previous, "nonmonotone weight distribution")
        counts.append(bound-previous)
        previous = bound
    require(previous==population, "incomplete weight distribution")
    return counts


def bonferroni_completions(length):
    """Cap each weight shell using all binary irreducibles of degrees 2 through 15."""
    root_degree, order = 15, 6
    irreducibles = {}
    for d in range(1,root_degree+1):
        irreducibles[d] = ((1 << d)-sum(e*c for e,c in irreducibles.items() if d%e==0))//d
    histogram = {(0,0):1}
    for d in range(2,root_degree+1):
        expanded = Counter()
        for (number,degree),count in histogram.items():
            for j in range(min(order-number,irreducibles[d])+1):
                expanded[number+j,degree+j*d] += count*comb(irreducibles[d],j)
        histogram = expanded
    scale = 1 << (order*root_degree)
    mean = sum((-1)**j*count*(scale >> e) for (j,e),count in histogram.items())
    # Count the possible nonprincipal additive characters by their modulus
    # degree. The sign of their actual coset phase can be discarded.
    multiplicities = Counter()
    for (j,e),count in histogram.items():
        if j:
            multiplicities[e] += count*(scale >> e)
    mass = Counter()
    for e,mult in multiplicities.items():
        for t,count in enumerate(functional_weight_counts(length,e)):
            mass[t] += mult*count
    envelope = [list(map(abs,krawtchouk(length,b,length))) for b in range(length//2+1)]
    for b in range(len(envelope)-2,-1,-1):
        envelope[b] = [max(x,y) for x,y in zip(envelope[b],envelope[b+1])]
    upper = unit_completions(length)
    for k,original in enumerate(upper):
        cap = mean*comb(length,k)+sum(v*envelope[b][k] for b,v in mass.items())
        upper[k] = min(original,cap//scale)
    return upper


def weight_bound(translated, tighter=False):
    cert = json.loads((DATA/'degree-1229-primitive-cubic-weight.json').read_text())
    n,d,w = 1229,cert['fixed'],cert['uniform_weight'] if translated else cert['weight']
    if tighter:
        w = cert['sieved_uniform_weight'] if translated else cert['sieved_weight']
    cap = bonferroni_completions if tighter else unit_completions
    f = cert['coefficients']
    q = 1<<n
    m = n-1-2*d
    Q = sum(a*a*comb(d,j) for j,a in enumerate(f))
    S = sum(abs(a)*comb(d,j) for j,a in enumerate(f))
    mean = Fraction(Q, 1<<d)
    error = Fraction(68*(12*d+13)*(isqrt(q)+1)*S*S,q*mean)
    if translated:
        low = [0]
        completions = cap(m)
    else:
        low = [a+b+c for a in (0,1) for b in (0,1) for c in (0,1) if (a^(a*b)^c)==1]
        require(sorted(low)==[1,1,2,3], "incorrect inverse cube-trace condition")
        completions = cap(m-3)
    heavy = 0
    for i in range(d+1):
        A = sum(a*k for a,k in zip(f,krawtchouk(d,i,len(f)-1)))
        tail = sum(v for c in low for k,v in enumerate(completions)
                   if (i+c+k)%2==1 and i+c+k+2>w)
        heavy += comb(d,i)*A*A*tail
    charge = Fraction(3*n*heavy, q*mean)
    success = exact_densities() - error - charge
    number = q*mean*success/(3*n*S*S)
    required_bits = ((621 if translated else 622) if tighter else (620 if translated else 621))
    require(number>1<<required_bits, "finite lower bound failed")
    print(f"Weight {w}, {d} specified leading coefficients. Normalized field error {float(error):.6f}, "
          f"heavy charge {float(charge):.6f}, verified count > 2^{(number.numerator//number.denominator).bit_length()-1}.")


if __name__ == '__main__':
    print("Degrees requiring a finite check:", all_degree_bound())
    for n, expected in [(1,(1,1,1)), (3,(3,3,2)), (5,(10,10,9)), (7,(35,35,34)), (9,(171,153,140))]:
        require(field_counts(n)==expected, "small-field census changed")
        print(n, expected)
    print("Both degree-1229 density intervals verified.", float(exact_densities()))
    weight_bound(False)
    weight_bound(True)
    weight_bound(False, tighter=True)
    weight_bound(True, tighter=True)
