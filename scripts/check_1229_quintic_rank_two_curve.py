"""Regenerate the projective rank-two Hermitian quintic calculation with Singular."""

import argparse
import json
from math import gcd
import re
import subprocess
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations, product

from check_1229_hermitian_descent import F, H0, H1, K, bits, element, pencil, scalar_groups
from check_1229_seroussi_quintic_pencil import ARCHIVE, factor_norm, require


def nullspace(columns):
    a = list(map(list, zip(*columns)))
    pivots = []
    for j in range(len(columns)):
        r = len(pivots)
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        a[r] = [v / a[r][j] for v in a[r]]
        for k in range(len(a)):
            if k != r and a[k][j]:
                a[k] = [v + a[k][j] * w for v, w in zip(a[k], a[r])]
        pivots.append(j)
    require(len(pivots) == 10, "wrong rank of the quintic divisibility map")
    for j in sorted(set(range(len(columns))).difference(pivots)):
        c = [F.zero() for _ in columns]
        c[j] = F.one()
        for i, k in enumerate(pivots):
            c[k] = a[i][j]
        yield c


def compact(h):
    return sum((H0**i * H1 ** (3 - i) * K(line) for i, line in enumerate(h)), K.zero())


def basis_and_minors(target):
    theta = F.gen()

    def parts(v):
        second = (v + v.frobenius(10)) / (theta + theta.frobenius(10))
        return v + theta * second, second

    units = []
    for i in range(4):
        h = [[F.zero() for j in range(4)] for k in range(4)]
        h[i][i] = F.one()
        units.append(h)
        for j in range(i):
            for c in (F.one(), theta):
                h = [[F.zero() for j0 in range(4)] for k in range(4)]
                h[i][j], h[j][i] = c, c.frobenius(10)
                units.append(h)

    def coord(p):
        return [v for i in range(5) for v in parts(p[i])]

    basis = [
        [[sum((c * h[i][j] for c, h in zip(cs, units)), F.zero()) for j in range(4)] for i in range(4)]
        for cs in nullspace([coord(compact(h) % target) for h in units])
    ]
    require(
        len(basis) == 6 and all((compact(h) % target).is_zero() for h in basis),
        "bad six-dimensional kernel",
    )
    indices = list(combinations(range(4), 3))
    minors = []
    for i, ii in enumerate(indices):
        for jj in indices[i:]:
            terms = defaultdict(lambda: F.zero())
            for js in permutations(jj):
                for k in product(range(6), repeat=3):
                    terms[tuple(sorted(k))] += (
                        basis[k[0]][ii[0]][js[0]] * basis[k[1]][ii[1]][js[1]] * basis[k[2]][ii[2]][js[2]]
                    )
            for index in range(2):
                polynomial = {k: parts(v)[index] for k, v in terms.items() if not parts(v)[index].is_zero()}
                if polynomial:
                    minors.append(polynomial)
    require(len(minors) == 16, "wrong number of cubic forms")
    return basis, minors


SINGULAR = r"""
ring R=(2^10,u),(x,y,z,w),dp;
option(redSB);
if (u^10+u^6+u^5+u^3+u^2+u+1 != 0) {print("ERROR field");quit;}
number t;
proc enumpts(ideal I,int n,int start){
 if(n==0){return(0);}
 if(n==1){print("HIT "+string(t)+" "+string(reduce(x,I))+" "+string(reduce(y,I))+" "+string(reduce(z,I))+" "+string(reduce(w,I)));return(1);}
 poly a,z0,tr; int j,k,v,nleft,nright; ideal I0,I1;
 for(j=start;j<40;j++){
  v=j div 10+1; a=reduce(var(v),I);
  if(deg(a)<1){j=10*v-1;}else{
   z0=u^(j%10)*a;tr=z0;
   for(k=1;k<10;k++){z0=reduce(z0^2,I);tr=tr+z0;}
   if(deg(tr)>0){
    I0=std(I+ideal(tr));I1=std(I+ideal(tr+1));nleft=vdim(I0);nright=vdim(I1);
    if(nleft<=0 || nright<=0 || nleft+nright!=n){print("ERROR split");return(-1);}
    return(enumpts(I0,nleft,j+1)+enumpts(I1,nright,j+1));
   }
  }
 }
 print("ERROR unresolved");return(-1);
}
proc solve(ideal J){
 ideal G=std(J);int d=vdim(G);ideal H;int n,k,j;
 if(d<0){print("ERROR positive-dimensional");return(0);}
 ideal fixed=0;poly a;
 for(j=1;j<=4;j++){a=var(j);for(k=1;k<=10;k++){a=reduce(a^2,G);}fixed[j]=a+var(j);}
 H=std(G+fixed);n=vdim(H);
 if(enumpts(H,n,0)!=n){print("ERROR count");}
 print("SLICE "+string(t)+" "+string(d)+" "+string(n));
}
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--singular", default="Singular")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only-points", action="store_true")
    args = ap.parse_args()
    require(1 <= args.jobs <= 1024, "worker count out of range")
    target = K([element(c) for c in json.loads(ARCHIVE.read_text())["quintic"]])
    basis, minors = basis_and_minors(target)
    conway = K([int(bool(0x46F & (1 << k))) for k in range(11)])
    u = min((v for v in scalar_groups()[1] if conway(v).is_zero()), key=bits)
    powers = [u**i for i in range(1023)]
    logs = {bits(v): i for i, v in enumerate(powers)}
    require(len(logs) == 1023, "Singular scalar map is not bijective")

    def polynomials(chart):
        variables = (
            ["0"] * chart + ["1"] + (["t", "x", "y", "z", "w"] if chart == 0 else list("xyzw")[: 5 - chart])
        )
        polys = []
        for f in minors:
            terms = []
            for exponents, coeff in f.items():
                factors = [variables[i] for i in exponents]
                if "0" in factors:
                    continue
                index = logs[bits(coeff)]
                factors = [("u^" + str(index) if index else "1"), *(v for v in factors if v != "1")]
                terms.append("*".join(factors))
            polys.append("+".join(terms) or "0")
        if chart:
            polys += list("xyzw")[5 - chart :]
        return ",".join(polys)

    scripts = []
    for i in range(args.jobs):
        calls = []
        for j in range(i - 1, 1023, args.jobs):
            calls.append("t=" + ("0" if j == -1 else "u^" + str(j)) + ";one();")
        scripts.append((0, "proc one(){ideal J=" + polynomials(0) + ";solve(J);}\n" + "\n".join(calls)))
    for i in range(1, 6):
        scripts.append((i, "t=0;ideal J=" + polynomials(i) + ";solve(J);"))

    def run(job):
        chart, s = job
        out = subprocess.run(
            [str(args.singular), "-q"],
            input=SINGULAR + "\n" + s + "\nquit;\n",
            text=True,
            capture_output=True,
            check=True,
        )
        require(
            "ERROR" not in out.stdout
            and not any(line.lstrip().startswith("?") for line in out.stdout.splitlines()),
            "Singular reported an error: " + out.stdout[-1000:],
        )
        return chart, out.stdout.splitlines()

    def decode(s):
        if s == "1":
            return F.one()
        if s == "0":
            return F.zero()
        require(re.fullmatch(r"u[0-9]*", s), "unexpected field coordinate")
        return powers[int(s[1:] or "1")]

    slices = {}
    points = set()
    counts = Counter()
    smooth = []
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for chart, lines in workers.map(run, scripts):
            checked = 0
            for line in lines:
                if line.startswith("SLICE "):
                    _, v, d, n = line.split()
                    key = (chart, v)
                    require(
                        key not in slices and (not chart and d == "20" or chart and n == "0"),
                        "incorrect projective slice",
                    )
                    slices[key] = int(n)
                    checked += 1
                if not line.startswith("HIT "):
                    continue
                require(not chart, "unexpected point at infinity")
                cs = [F.one(), *map(decode, line.split()[1:])]
                coord = tuple(map(bits, cs))
                require(coord not in points, "duplicate projective point")
                points.add(coord)
                h = [
                    [sum((v * p[i][j] for v, p in zip(cs, basis)), F.zero()) for j in range(4)]
                    for i in range(4)
                ]
                for rr in combinations(range(4), 3):
                    for cc in combinations(range(4), 3):
                        require(
                            sum(
                                (h[rr[0]][i] * h[rr[1]][j] * h[rr[2]][k] for i, j, k in permutations(cc)),
                                F.zero(),
                            ).is_zero(),
                            "rank exceeds two",
                        )
                require(
                    any(h[i][i] * h[j][j] != h[i][j] * h[j][i] for i, j in combinations(range(4), 2)),
                    "rank below two",
                )
                rest, rem = divmod(compact(h), target)
                require(rem.is_zero(), "quintic missing")
                ds = [p.degree() for p, e in rest.factor()[1] for _ in range(e)]
                counts[max(ds)] += 1
                if not args.only_points and max(ds) <= 4:
                    members = pencil(h)
                    signed = Counter()
                    raw = Counter()
                    for g, side in [*((g, 1) for g in members), (rest, -1024)]:
                        for p, multiplicity in g.factor()[1]:
                            if p.degree() < 2:
                                continue
                            raw[p.degree()] += multiplicity
                            for mask, e in factor_norm(p).items():
                                signed[mask] += side * multiplicity * e
                    net = Counter(
                        (mask.bit_length() - 1) // gcd(20, mask.bit_length() - 1)
                        for mask, e in signed.items()
                        if e
                    )
                    require(raw == net, "raw and signed place counts differ")
                    ns = [net[d] for d in (2, 3, 4)]
                    smooth.append((ns[0] + 492 * ns[1] + 1029 * ns[2], ns[0], ns[1], ns[2]))
            require(checked > 0, "Singular output omitted slices")
    freq = Counter(n for (chart, t), n in slices.items() if not chart)
    require(
        len(slices) == 1029
        and len(points) == sum(slices.values()) == 1036
        and freq == {0: 359, 1: 402, 2: 184, 3: 52, 4: 25, 5: 2},
        "point count differs",
    )
    require(
        counts[3] == 4 and counts[4] == 39 and sum(counts[d] for d in (0, 1, 2)) == 0,
        "smooth compact counts differ",
    )
    print("1036 points. Compact maximum degree:", dict(sorted(counts.items())))
    if not args.only_points:
        require(
            sorted(smooth)[:2] == [(155566, 541, 313, 1), (157571, 533, 315, 2)]
            and min(s[2] for s in smooth if not s[3]) == 331,
            "winning scores differ",
        )
        print("Smallest costs and raw numbers of quadratics, cubics, quartics:", sorted(smooth)[:4])


if __name__ == "__main__":
    main()
