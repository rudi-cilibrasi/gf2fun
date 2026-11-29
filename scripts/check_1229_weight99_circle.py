"""Verify the sparse-root logarithms and quadratic and sextic lifts of the weight-99 record.

Compile the adjacent C++17 source with -O3 -fopenmp -lntl -lgmp and pass
--backend PATH to replay all 2,912 circle orders and the degree-7,374 checks.
The separate full interval replay is check_1229_order_interval_relations.py
BACKEND --taps 3 9 768 --baby-bits 30 --giant-bits 34.
"""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
import io
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz

from check_1229_cubic_constant_descent import field_context
from check_1229_elliptic_norm_divisibility import ARCHIVE, DIGEST
from check_1229_elliptic_primitive_lifts import half_trace
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import check_collision, require
from check_1229_weighted_cubic_fibres import trisection_mask
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES, check_known_order
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate, mask_of

Q = GROUP + 2
M = prod(PRIMES[:3])
TAPS = (3,9,768)


def read(stem):
    return json.loads((DATA / f"degree-{stem}.json").read_text())


def interval_bounds():
    """Combine the independently replayable interval and cubic order tests."""
    wheel_primes = (3,5,7,11,13,17)
    period = 4*prod(wheel_primes)
    residues = 2*prod(p-1 for p in wheel_primes)
    width = period*((1<<30)//residues)
    giants = 1<<34
    endpoint = 1+2*N*width*giants
    require(width == 5947441500 and width//period*residues == 1073664000
            and endpoint == 251149264161853145088001 and gcd(COFACTOR,endpoint) == 1,
            "incorrect projected-order endpoint")
    check_known_order(modulus(N,TAPS))
    table = read("1229-weighted-cubic-fibres")
    winner, = [r for r in table["records"] if r["c"] == 0 and r["mode"] == 2]
    require(winner["taps"] == [N-j for j in reversed(TAPS)] and winner["weight"] == 99,
            "incorrect cubic input or orientation")
    cubic,_ = field_context(3*N,int(winner["mask"],16))
    z = cubic.gen()
    q = GROUP+1
    relative = q*q+q+1
    norm = z**relative
    beta = norm**((2*q-1)//3)
    require(z**3+z == norm == beta**3 and 1+sum((beta**j for j in (*TAPS,N)),cubic.zero()) == 0,
            "incorrect cubic norm or sparse root")
    primes = table["relative_primes"]
    known_relative = prod(primes)
    residual,remainder = divmod(relative,known_relative)
    require(not remainder and gcd(GROUP,relative) == gcd(known_relative,residual) == 1
            and len(set(primes)) == len(primes) == 7 and all(fmpz(p).is_prime() for p in primes),
            "incorrect relative factorization")
    u = z**GROUP
    projection = u**residual
    require(projection**known_relative == 1 and
            all(projection**(known_relative//p) != 1 for p in primes) and u**known_relative != 1,
            "missing cubic relative-order component")
    sieve = table["relative_progression"]
    floor = 1+6*N*2**(2*sieve["log_block"])
    require(floor == 506737421451265 and gcd(sieve["product"],residual) == 1,
            "incorrect relative prime floor")
    base_order = KNOWN*endpoint
    cubic_order = base_order*known_relative*floor
    limits = [base_order,cubic_order,Q*base_order,3*Q*cubic_order]
    require([(v**1000).bit_length()-1 for v in limits] == [364210,753193,1593210,1983778],
            "incorrect downstream order bounds")
    print("Interval arithmetic and direct cubic powers give order bounds of "
          "2^364.210, 2^753.193, 2^1593.210 and 2^1983.778.")


def field_logs(data, relative):
    model, = [row for row in read("1229-frobenius-models") if row["q"] == 1024]
    mod = int(model["modulus_hex"],16)
    require(mod == int(read("1229-q1024-certificate")["modulus_hex"],16), "wrong certified generator")
    f = polynomial(mod)
    r = polynomial(int(data["beta_hex"],16))
    sparse = modulus(N,TAPS)
    require(sparse.compose_mod(r,f) == 0 and
            coordinate(sparse).compose_mod(r,f) == polynomial(int(model["period_hex"],16)),
            "wrong sparse root or Gauss embedding")
    g = polynomial(2)
    values = {"root":r, "oneplus":r+1, "q3":r.pow_mod(3,f)+1}
    for name,value in values.items():
        row = data["logarithms"][name]
        e = row["exponent"]
        require(0 <= e < M and [e%p for p in PRIMES[:3]] == row["residues"], "incorrect CRT")
        check_collision(row["collision"],e%PRIMES[2],PRIMES[2])
        require(g.pow_mod(e*(GROUP//M),f) == value.pow_mod(GROUP//M,f),
                f"incorrect original-field logarithm for {name}")
    e = data["logarithms"]["root"]["exponent"]
    # K[omega], omega^2+omega+1=0; the half-trace fixes the sign of t.
    K, ring = field_context(N,mod)
    beta = K(list(map(int,r)))
    omega = ring.gen()
    extension = omega*omega+omega+1

    def lift(trace):
        v = 1+trace**-2
        b = half_trace(v,N)
        require(b*b+b == v, "incorrect half trace")
        t = ring([trace*b,trace])
        require((t*t+ring([trace])*t+1) % extension == 0 and t.pow_mod(Q,extension) == 1
                and all(t.pow_mod(Q//p,extension) != 1 for p in relative), "incorrect circle generator")
        return t

    t = lift(beta**3)
    ref = lift(K.gen()**21)
    ext = data["quadratic"]
    require([hex(mask_of(t[j].polynomial())) for j in (0,1)] == ext["t_coefficients"],
            "wrong fixed circle root")
    residue = ext["fixed_circle_log_7377"]
    require(0 < residue < 7377 and t.pow_mod(Q//7377,extension) ==
            ref.pow_mod(residue*(Q//7377),extension), "wrong fixed circle logarithm")
    for name,m,root,k in (("to_g_times_t",Q,t,1),("to_g_times_t0",7377,ref,residue)):
        h = int(ext[name])
        require(0 <= h < M*m and (2*h-3*e)%M == 0 and (2*h-k)%m == 0,
                "wrong quadratic-component CRT")
        power = GROUP*Q//(M*m)
        require((t+1).pow_mod(power,extension) == (root*ring([K.gen()])).pow_mod(h*power,extension),
                "wrong quadratic field logarithm")
    print(f"The sparse root has log {e} mod {M}; its two translates and both quadratic logarithms verified.")


def census(relative, backend):
    supports = gzip.decompress(SUPPORTS.read_bytes())
    classes = gzip.decompress(ARCHIVE.read_bytes())
    require(sha256(supports).hexdigest() == SUPPORT_DIGEST and sha256(classes).hexdigest() == DIGEST,
            "wrong oriented support archive")
    symmetric, translated = [],[0]*(N+1)
    v = u = 1
    for k in range(N+1):
        symmetric.append(v<<(N-k))     # X^n (X+1/X)^k
        translated[N-k] = u<<(2*(N-k))  # (X+1)^n ((X+1)+1/(X+1))^(n-k)
        v ^= v<<2
        u ^= u<<1
    rows, expected = [],[]
    minima = {}
    target = 0
    for i,row in enumerate(csv.DictReader(io.StringIO(supports.decode("ascii")))):
        direct = tuple(int(row[k]) for k in "abc")
        reciprocal = tuple(N-e for e in reversed(direct))
        for j,(r,beta) in enumerate(((direct,reciprocal),(reciprocal,direct))):
            flag = classes[2*i+j]
            require(flag in (0,1,2,4,5,6), "invalid signed elliptic component")
            if not flag&4:
                continue
            require(int(row["missing_mask"]) == 0, "an input misses a known binary prime")
            rows.append(beta)
            nonsplit = bool(flag&3)
            code = 0 if nonsplit else 1
            if beta == (3,406,1076):
                require(nonsplit, "unrecognized sole exceptional circle")
                code = 2
            expected.append(code)
            for mode, powers in enumerate((symmetric,translated)):
                mask = trisection_mask(r,powers)
                require(mask.bit_length() == 2*N+1 and mask&1, "invalid lift polynomial")
                weight = mask.bit_count()
                key = nonsplit,mode
                if key not in minima or weight < minima[key][0]:
                    minima[key] = weight,[beta]
                elif weight == minima[key][0]:
                    minima[key][1].append(beta)
                if beta == TAPS:
                    require(weight == (81,289)[mode], "wrong record weight")
                    if not mode:
                        target = mask
    require(Counter(expected) == {0:1954,1:957,2:1} and minima == {
        (True,0):(81,[TAPS]),(True,1):(119,[(3,1172,1205)]),
        (False,0):(113,[(3,198,384)]),(False,1):(101,[(3,1211,1214)]),
    }, "wrong census totals or minima")
    print("All 2,912 reciprocal and translated polynomial weights verified.")
    if backend:
        header = " ".join(map(str,relative))+"\n"
        inputs = "".join("%d %d %d\n"%row for row in rows)
        run = subprocess.run([backend],input=header+inputs,text=True,capture_output=True,check=True)
        require(list(map(int,run.stdout.splitlines())) == expected, "circle order census differs")
        winner, = [r for r in read("1229-weighted-cubic-fibres")["records"] if r["c"]==0 and r["mode"]==2]
        source = header+f"{target} {int(winner['mask'],16)}\n"
        check = subprocess.run([backend,"record"],input=source,text=True,capture_output=True,check=True)
        require(check.stdout.splitlines() == ["verified record"], "sextic verification failed")
        print("Exact circle orders and the weight-81/99 sextic trace and norm verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="adjacent compiled NTL source")
    args = parser.parse_args()
    data = read("1229-weight99-circle")
    primes = read("2458-projective-orders")["relative_primes"]
    require(primes[:2] == [3,2459] and prod(set(primes)) == Q and all(fmpz(p).is_prime() for p in primes)
            and gcd(3*Q,(GROUP+1)**3-1)==1, "incorrect circle factorization")
    field_logs(data,primes)
    interval_bounds()
    census(primes,args.backend.resolve() if args.backend else None)


if __name__ == "__main__":
    main()
