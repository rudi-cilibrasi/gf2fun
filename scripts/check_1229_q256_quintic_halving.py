"""Replay the binary degree-1229 Product descent in the quaternary quintic model.

Pass the executable built from scripts/check_1229_q256_quintic_halving.cpp.
"""
import argparse
import gzip
import json
import pathlib
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from flint import fq_default_ctx, fq_default_poly_ctx
from check_factor_base import DATA, modulus, polynomial
from check_1229_q256_quintic_models import model_field


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def read_row(line):
    return tuple(int(f, 16) for f in line)


def degree(f):
    return max(f[0].bit_length(), f[1].bit_length()) - 1


def halving(backend, native):
    headers = [f"{k} " + " ".join(map(str, [*d, *s])) for k, (d, s) in native]
    proc = subprocess.run([str(backend.resolve())], input="\n".join(headers)+"\n",
                          text=True, check=True, capture_output=True)
    bags = {k: [] for k, _ in native}
    for line in proc.stdout.splitlines():
        k, dyad, a, b = map(int, line.split())
        require(k in bags and dyad in (0,1) and min(a,b) >= 0, "unexpected secant row")
        bags[k].append(((a,b), 1 if dyad == 0 else -256))
    return bags


def check(backend, workers):
    archive = DATA / "degree-1229-q256-quintic-halving.json.gz"
    with gzip.open(archive, "rt") as stream:
        rows = json.load(stream)
    require((rows["data_degree"], rows["den_mask"]) == (2935,320), "incorrect dyadic model")
    f, omega = model_field(2935,320)
    def evaluate(d):
        return (polynomial(d[0]) + polynomial(d[1])*omega) % f

    def norm(y):
        return y*y.pow_mod(1 << 1229, f) % f

    secants = [read_row(d) for d in rows["shape_coeff"]]
    f4 = fq_default_ctx(2, 2, "w")
    ring = fq_default_poly_ctx(f4)
    fl = [f4([i & 1, i >> 1]) for i in range(4)]
    r = polynomial(int(rows["root"], 16))
    require(r.degree()<1229*2 and modulus(1229,(27,50,77)).compose_mod(r,f)==0 and
            r.pow_mod(1<<1229,f)==r, "incorrect scalar in the sparse root subfield")
    require([degree(v) for v in secants] == [1,1,2,8,1216], "incorrect factor lengths")
    require(secants[:4] == [(2,1),(3,1),(7,3),(345,246)],
            "incorrect four dyadic factors of the secant row")
    small = polynomial(1)
    for piece in secants[:-1]:
        a, b = piece
        polynomial_flats = [fl[((a >> i) & 1)+2*((b >> i) & 1)] for i in range(degree(piece)+1)]
        require(ring(polynomial_flats).is_irreducible(), "invalid quaternary dyadic place")
        small = small*evaluate(piece) % f
    require(omega*small*evaluate(secants[-1]) % f == r.pow_mod(1 << 1181, f),
            "raw scalar datum does not equal the root conjugate")
    objects = [(read_row(d["parent"]), read_row(d["section"])) for d in rows["matrices"]]
    require(len(objects)==262 and len({t for t, _ in objects})==262 and
            objects[0][0]==secants[-1] and all(degree(t)==608 for t,_ in objects[1:]) and
            all(len(m)==4 for _, m in objects), "invalid dyadic sections or matrices")
    x = polynomial(2)
    h1 = norm(x**4 + x**3)
    dyadic_rows = list(enumerate(objects))
    frontier = Counter()
    data = None
    def native(block):
        return halving(backend, block)
    batches = [dyadic_rows[i:i+6] for i in range(0,len(dyadic_rows),6)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for batch in pool.map(native, batches):
            for m, dyad in batch.items():
                place = objects[m][0]
                B = dict(dyad)
                require(len(B)==len(dyad)==261 and
                        Counter(B.values())=={1:257,-256:4} and
                        all(degree(z)==degree(place)//2 for z in B), "incomplete dyadic position")
                rem = out = polynomial(1)
                for v,factor_row in dyad:
                    if factor_row==1:
                        out=out*evaluate(v)%f
                    else:
                        rem=rem*evaluate(v)%f
                left = norm(evaluate(place)*rem % f).pow_mod(256,f)
                right = norm(out)*h1.pow_mod(256*(degree(place)//2),f) % f
                require(left==right, f"incorrect binary field action in row {m}")
                if m==0:
                    require(set(B)=={p for p,_ in objects[1:]}, "wrong quaternary input cross section")
                    data=B
                else:
                    require(data is not None, "model archive lacks the first half-field orbit")
                    for v,d in dyad:
                        frontier[v] += d*data[place]
    norms = {1:66049, -256:2056, 65536:16}
    require(len(frontier)==68121 and Counter(frontier.values())==norms,
            "wrong signed secant incidence")
    lookup = {}
    for d,sec in frontier.items():
        lookup[sec] = lookup.get(sec,polynomial(1))*evaluate(d)%f
    frame = 256**2*608 + 256*304*(257-4*256)
    require(frame==-19845120, "unrecognized denominator correction")
    result = norm(small).pow_mod(256**2,f)*h1.xgcd(f)[1].pow_mod(-frame, f)
    result = result % f
    for k,d in lookup.items():
        z=norm(d)
        if k<0:
            z=z.xgcd(f)[1]%f
        result=result*z.pow_mod(abs(k),f)%f
    require(result==r.pow_mod(1<<1198,f), "incomplete or incorrect scalar calculation")
    print("All 262 native norm identities and the final degree-1229 scalar pass.")
    print("Quaternary places and signed multiplicities:", len(frontier), norms, "secant denominator", frame)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend",type=pathlib.Path)
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    if args.workers<1:
        parser.error("workers must be positive")
    check(args.backend,args.workers)
