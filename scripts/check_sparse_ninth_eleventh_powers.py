"""Classify sparse ninth and eleventh powers of primitive binary pentanomials.

Compile check_sparse_power_collision_flats.cpp with C++17 and supply its path.
Dependencies are python-flint, NumPy and SymPy. No files are downloaded.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path
import subprocess

from check_cubed_parity import polynomial
from check_cubing_chains import primitive
from check_large_trinomial_samples import samples
from power_images import power_characteristic
from check_three_point_sparse_pullbacks import require


def norm_pattern(m, residues):
    # Coefficient masks in F_2[zeta], with zeta a root of Phi_m.
    modulus = {9:0x49, 11:0x7ff, 13:0x1fff}[m]
    size = 1 << (modulus.bit_length()-1)
    multiplies = [list(range(size))]
    for _ in range(m):
        multiplies.append([(a << 1) ^ (modulus if a << 1 >= size else 0)
                           for a in multiplies[-1]])
    require(multiplies[m] == multiplies[0] and
            len({p[1] for p in multiplies[:m]}) == m, "incorrect primitive root of unity")
    poly = {0:1}
    for j in range(m):
        result = {}
        for i,e in enumerate(residues):
            scalar = multiplies[j*e % m]
            for v,c in poly.items():
                w = v + (1 << (4*i))
                result[w] = result.get(w,0) ^ scalar[c]
        poly = {v:c for v,c in result.items() if c}
    out = []
    for z,c in poly.items():
        v = tuple((z >> (4*i)) & 15 for i in range(5))
        require(c == 1 and sum(v) == m and
                sum(a*b for a,b in zip(v,residues)) % m == 0, "norm descent failed")
        out.append(v)
    return out


def profiles(m):
    units = [u for u in range(1,m) if gcd(u,m) == 1]
    return sorted({min(tuple(sorted(u*(e-b) % m for e in r)) for b in set(r) for u in units)
                   for r in combinations_with_replacement(range(m),5)
                   if gcd(m,*(e-r[0] for e in r)) == 1})


def combine(a,b,i,j):
    return tuple(i*x+j*y for x,y in zip(a,b))


def family(m, points, residues):
    labels = dict(zip(points,residues))
    if m in (11,13):
        step = 2 if m == 11 else 4
        for pts in combinations(sorted(points),4):
            a,b,c,d = pts
            if (combine(b,a,step,1-step) == c and combine(b,a,step+1,-step) == d
                    and len({labels[p] for p in pts}) == 1):
                return True
        return False
    # o, o+a, o+2a, o+a+c, o+2c with c=0 mod 9 and 3 not dividing a.
    for o,p,t in permutations(points,3):
        if (labels[p]-labels[o]) % 3 == 0 or (labels[t]-labels[p]) % 9:
            continue
        two_a = combine(p,o,2,-1)
        two_c = combine(o,combine(t,p,1,-1),1,2)
        if ({o,p,t,two_a,two_c} == set(points) and
                (labels[two_a]-2*labels[p]+labels[o]) % 9 == 0 and
                (labels[two_c]-labels[o]) % 9 == 0):
            return True
    return False


def integer_family(m, s):
    return family(m,[(v,) for v in s],[v % m for v in s])


def classify(m, backend, jobs=1):
    require(1 <= jobs <= 8, "use one to eight profile workers")
    groups = []
    count = 0
    for r in profiles(m):
        terms = norm_pattern(m,r)
        if len(terms)%2 == 0:
            continue
        count += 1
        block = [" ".join(map(str,[*r,len(terms)]))]
        block.extend(" ".join(map(str,v[1:])) for v in terms)
        groups.append("\n".join(block))
    require(count == {9:19,11:30,13:43}[m],"wrong formal profile count")
    def run_group(blocks):
        inputs = "\n".join([str(m),*blocks])+"\n"
        return subprocess.run([backend.resolve()], input=inputs, text=True,
                              capture_output=True, check=True).stdout

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        output = "".join(pool.map(run_group, [groups[j::jobs] for j in range(jobs)]))
    exceptional = set()
    planes = 0
    for line in output.splitlines():
        tag,*words = line.split()
        vals = list(map(int,words))
        if tag == "family":
            d = vals[0]
            pts = [tuple(vals[i:i+d]) for i in range(6,len(vals),d)]
            require(d == 2 and family(m,pts,vals[1:6]), "unclassified rational family")
            planes += 1
        else:
            s = tuple(vals)
            require(tag == "support" and len(s) == 5 and s[0] == 0 and
                    s == tuple(sorted(set(s))) and gcd(*s) == 1, "invalid exceptional support")
            if not integer_family(m,s):
                exceptional.add(s)
    require(planes == {9:2,11:12,13:12}[m], "wrong count of labeled family planes")
    return exceptional


def audit(m, exceptional):
    expected = {9:(206,585,92,58,23,34),11:(286,40,105,64,17,46),13:(335,34,118,78,29,74)}[m]
    require((len(exceptional), max(s[-1] for s in exceptional)) == expected[:2],
            "wrong number or largest degree of exceptions")
    irreducible = {s for s in exceptional if polynomial(s).is_irreducible()}
    sources = {s for s in irreducible if primitive(polynomial(s),s[-1])}
    require((len(irreducible),len(sources),max(s[-1] for s in sources),
             sum(gcd(m,(1 << s[-1])-1) == 1 for s in sources)) == expected[2:],
            "primitive census differs")
    for s in exceptional:
        image = power_characteristic(s,m)
        require(len(image) in (3,5) and polynomial(image).compose_mod(polynomial((m,)),polynomial(s)) == 0,
                "direct characteristic polynomial differs")
    # An independent bounded search uses no flats or residue patterns.
    direct = set()
    for n in range(4,expected[4]+1):
        for taps in combinations(range(1,n),3):
            s = (0,*taps,n)
            f = polynomial(s)
            if f.is_irreducible() and primitive(f,n) and len(power_characteristic(s,m)) <= 5:
                if not integer_family(m,s):
                    direct.add(s)
    require(sources == direct, "direct bounded census differs")
    chains = Counter()
    for s in sources:
        if gcd(m,(1 << s[-1])-1) == 1:
            t = power_characteristic(s,m)
            if len(t) == 5 and len(power_characteristic(t,m)) == 5:
                chains[s[-1]] += 1
    require(max(s[-1] for s in irreducible) == {9:23,11:40,13:29}[m], "wrong irreducible cutoff")
    require(chains == {9:{7:6},11:{7:2,8:4},13:{7:2,8:8,11:4,13:4}}[m], "wrong three-pentanomial chains")
    print(f"m={m}: {len(exceptional)} exceptional supports, {len(irreducible)} irreducible, "
          f"{len(sources)} primitive, {expected[-1]} primitive images; "
          f"maximum primitive exceptional degree {expected[4]}.", flush=True)


def check_four_term_powers():
    # Factor every normalized constant-one tetranomial through degree 36.
    for n in range(3,37):
        for a,b in combinations(range(1,n),2):
            if gcd(n,a,b) != 1:
                continue
            f = polynomial((0,a,b,n))
            multiplicities = [k for _,k in f.factor()[1]]
            m = gcd(*multiplicities)
            odd = m//(m & -m)
            shape = (n-1) & (n-2) == 0 and (a,b) == (1,n-1)
            require((odd > 1) == shape, "four-term odd-power classification failed")

    from flint import fq_default_ctx, fq_default_poly_ctx
    field = fq_default_ctx(2,2)
    ring = fq_default_poly_ctx(field)
    choices = (field.one(),field.gen(),field.gen()+1)
    for n in range(3,13):
        for a,b in combinations(range(1,n),2):
            if gcd(n,a,b) != 1:
                continue
            for ca,cb,cn in product(choices,repeat=3):
                coeffs = [field.zero()]*(n+1)
                coeffs[0],coeffs[a],coeffs[b],coeffs[n] = field.one(),ca,cb,cn
                f = ring(coeffs)
                m = gcd(*(e for _,e in f.factor()[1]))
                odd = m//(m & -m)
                predicted = (n-1) & (n-2) == 0 and (a,b) == (1,n-1) and f == ring([1,ca])**n
                require((odd > 1) == predicted, "four-term coefficient classification failed")


def large_pairs():
    n = 42643801
    taps = [55981,3706066,3896488,12899278,20150445]
    require([s for s in taps if any(e % 33 == 0 for e in (s,n-s,n))] == [55981,3896488],
            "incorrect set of eligible large-degree trinomials")
    ties = samples(n,taps)
    example = {(row[4], row[5]):tuple(row[1:4]) for row in ties if row[6] == 0}
    for tap in (55981,3896488):
        u,rem = divmod(n-tap,33)
        require(rem == 0 and example[tap,3] == (tap,tap+11*u,tap+22*u) and
                example[tap,33] == (tap,tap+u,tap+32*u), "large primitive link disagrees")
    print("Degree 42,643,801: four directed eleventh-power pairs including reciprocals.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend",type=Path)
    parser.add_argument("--power",type=int,choices=(9,11))
    args = parser.parse_args()
    check_four_term_powers()
    large_pairs()
    for power in ([args.power] if args.power else [9,11]):
        audit(power, classify(power,args.backend))
