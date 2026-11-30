"""Verify the 564 quartic norm logarithm equations in two actual Seroussi descents.

The replay uses CPython 3.11, NumPy and python-flint 0.9.0. The optional NTL backend checks the
original ten-conjugate field norms, powers, and all four known primary orders.
Compile it with c++ -O3 scripts/check_1229_height_two_norm_bank.cpp -lntl.
Supply --cofactor with the checked 524800-scalar vector to recover logs modulo C.
--saved-cofactor verifies a packed 564-exponent receipt directly by field powering.
"""
import argparse
import gzip
from itertools import combinations, permutations
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two import CERTIFICATE, binary_polynomial
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import F, K, Q, T, bits, element, matrix
from check_1229_seroussi_sextic_descent import RECEIPT, conjugate, quadratic, quadratic_label
from check_1229_translated_circles import Constants
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA


BANK = DATA / "degree-1229-seroussi-sextic-quartics.json.gz"


def multiplicity(poly, prime):
    if poly.is_zero():
        raise ValueError("zero polynomial has no finite multiplicity")
    n = 0
    while True:
        poly, rem = divmod(poly, prime)
        if not rem.is_zero():
            return n
        n += 1


def parent(forms, target, u, h):
    H = matrix([element(v) for v in forms])
    require(sum((H[0][i]*H[1][j]*H[2][k] for i,j,k in permutations(range(3))), F.zero()) == 0
            and any(H[i][i]*H[j][j] != H[i][j]*H[j][i] for i,j in combinations(range(3),2)),
            "invalid rank-two parent")
    source = sum((z*T**(i+j*Q) for i,r in enumerate(H) for j,z in enumerate(r)),K.zero())
    compact = sum((z*u**i*h**(2-i)*T**j for i,r in enumerate(H) for j,z in enumerate(r)),K.zero())
    residual, rem = divmod(compact,target)
    require(rem.is_zero() and not residual.is_zero() and all(p.degree()<=2 for p,_ in residual.factor()[1]),
            "wrong primary cubic or residual")
    return source,residual


def scalar_indices(field, restrict):
    lookup = np.full(Q*Q,-1,dtype=np.int32)
    lookup[np.frombuffer(labels(),dtype="<u4")] = np.arange(Q*(Q+1)//2)
    trace = field.elements ^ field.bar
    norm = field.multiply(field.elements,field.bar)
    index = lookup[Q*restrict[trace]+restrict[norm]]
    require(index.min()==0 and index.max()+1 == Q*(Q+1)//2,"wrong scalar norm indices")
    return index


def circle(field, real, a, b, c):
    m, bar = field.multiply,field.bar
    require(bar[a]==a and bar[c]==c and m(a,c)!=m(b,bar[b]),"degenerate Hermitian circle")
    def inv(v):
        require(v!=0,"division by zero")
        return field.power[-int(field.log[v]) % (Q*Q-1)]
    if a:
        t = m(b,inv(a))
        points = field.circle_points(bar[t],m(t,bar[t])^m(c,inv(a)))
    else:
        translate = m(m(c,2),inv(2^bar[2]))
        points = m(real^translate,inv(b))
    require(len(points)==Q+int(a!=0) and np.unique(points).size==len(points) and
            not np.any(m(a,m(points,bar[points]))^m(b,points)^m(bar[b],bar[points])^c),
            "incorrect split source")
    return points


def packed_cofactor(path):
    with gzip.open(path,"rb") as stream:
        header=stream.read(8)
        require(header==struct.pack("<4sI",b"SS24",564),"incorrect cofactor receipt header")
        values = [int.from_bytes(stream.read(118),"little") for _ in range(564)]
        require(stream.tell()==8+564*118 and not stream.read(1) and max(values)<COFACTOR,
                "truncated or noncanonical cofactor receipt")
    return values


def run(backend=None, cofactor=None, saved=None):
    if saved and not backend:
        raise ValueError("provide --backend to verify a saved C exponent by field powering")
    with gzip.open(BANK,"rt") as stream:
        bank = json.load(stream)
    archive = json.loads(RECEIPT.read_text())
    with gzip.open(CERTIFICATE,"rt") as stream:
        cert = json.load(stream)
    theta = element(cert["constant_generator_in_quadratic_extension"])
    embed = [binary_polynomial(i,K)(theta) for i in range(Q)]
    restrict = np.full(Q*Q,-1,dtype=np.int32)
    real = np.array([bits(v) for v in embed],dtype=np.int32)
    restrict[real] = np.arange(Q)
    field = Constants()
    index = scalar_indices(field,restrict)
    small = np.frombuffer(gzip.decompress((DATA/"degree-1229-height-two-radon-36871.bin.gz").read_bytes()),
                          dtype="<u2")
    logs = cofactor_exponents(cofactor) if cofactor else small.tolist()
    modulus = COFACTOR if cofactor else 36871
    require(len(logs)==len(small)==Q*(Q+1)//2 and int(small[0])==logs[0]==1,"wrong base vector")
    u, h = embed[6],T*T+T+embed[246]
    rows = []
    if saved:
        masks = sorted(int(r[1],16) for blocks in bank.values() for _,records in blocks for r in records)
        saved_exponents = dict(zip(masks,packed_cofactor(saved),strict=True))
        modulus = COFACTOR
    seen = set()
    output = {}
    for name, blocks in bank.items():
        output[name] = {}
        target = K([element(i) for i in archive[name]["relative_factor"]])
        require(target.is_irreducible(),"reducible primary target")
        for forms, records in blocks:
            source, residual = parent(forms,target,u,h)
            for label,mask,a,b,c,small_log,coordinate in records:
                L, Bmask = int(label,16),int(mask,16)
                prime = quadratic(L)
                dual = conjugate(prime)
                Bprime = prime*dual
                packed = sum(int(restrict[bits(v)]) << (10*i) for i,v in enumerate(Bprime))
                require(prime.is_irreducible() and dual!=prime and L==quadratic_label(prime) and
                        packed==Bmask and Bmask not in seen, "wrong or repeated B-quartic")
                seen.add(Bmask)
                signed = sum(multiplicity(source,p)-Q*multiplicity(residual,p) for p in (prime,dual))
                require(signed!=0,"quartic cancels in its primary equation")
                points = circle(field,real,a,b,c)
                linear,rem = divmod((element(a)*T+element(b))*u+(element(b)**Q*T+element(c))*h,prime)
                require(rem.is_zero() and 0<=linear.degree()<=1,"invalid secondary compact residual")
                residual_index = int(index[bits(linear[0]/linear[1])]) if linear.degree()==1 else None
                source_indices = index[points]

                def logarithm(vector, order):
                    value = sum(int(vector[i]) for i in source_indices)-1
                    if residual_index is not None:
                        value -= Q*int(vector[residual_index])
                    return value*pow(Q,-1,order)%order

                require(logarithm(small,36871)==small_log,"wrong calibration logarithm")
                if saved and not cofactor:
                    e = saved_exponents[Bmask]
                else:
                    e = logarithm(logs,modulus)
                if saved:
                    require(e==saved_exponents[Bmask],"cofactor receipt differs from circle reconstruction")
                output[name][mask] = str(e)
                rows.append((Bmask,int(coordinate,16),e))
        require(len(output[name])=={"sextic":365,"cubic":199}[name],"wrong quartic count")
        print(f"{name}: {len(blocks)} primary pencils, {len(output[name])} distinct verified places, "
              f"{sum(gcd(int(v),modulus)==1 for v in output[name].values())} unit exponents.",flush=True)
    require(len(rows)==len(seen)==len({coord for _,coord,_ in rows})==564,
            "incomplete bank or repeated norm coordinate")
    if backend:
        model, = [r for r in cert["models"] if (r["u"],r["v"])==(6,246)]
        binary = int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"],16)
        w0, = [r for r in json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())["elements"]
               if r["name"]=="W0"]
        header = [int(model["binary_modulus_hex"],16),binary,int(model["constant_generator_hex"],16),
                  int(model["certified_generator_hex"],16),int(w0["power_basis_hex"],16),modulus,*PRIMES,len(rows)]
        data = "\n".join(" ".join(map(str,r)) for r in [header,*rows])+"\n"
        subprocess.run([str(backend.resolve())],input=data,text=True,check=True)
    return {"modulus":str(modulus),"logs":output}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path)
    parser.add_argument("--cofactor",type=Path)
    parser.add_argument("--saved-cofactor",type=Path)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    result = run(args.backend,args.cofactor,args.saved_cofactor)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
