"""Pilot the normalized (6,285) matrix modulo 36871.

Run --prepare for CPU verification of every compact cubic and the two poles.
Use --work-dir DIR to generate 1049600 scalar moments with CuPy and verify
the full Hankel rank with FLINT and compare the moment and recurrence digests
to the published receipt. A saved stream avoids repeating the GPU run.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

import numpy as np

from check_1229_height_two_radon import P, rank_moments
from check_1229_height_two_translated_circles import Q, model, require, scalar_table
from phase2_minpoly import half_gcd_minpoly
from check_1229_height_two import CERTIFICATE
from check_degree_1229 import PRIMES
from check_factor_base import DATA


NORM_COORDINATE = int(
    "d56302cc448faa91aa0bfff86b054ecf44b0ca41143aceff72269e48dd7167765ccd305b6fde5d5f"
    "24acc0e4d7f00c8a306adf85d93a8fcba3bda34483440e38b26f02d476e428ddfcb23d2f66584f29"
    "7541b165e73d3dd0927563fd5f08c6b9069874cd71a4d34d68647d576ae04940d6a8837087dd1571"
    "4c67080cde6d783be5ce7c5b8d973c3146216200b1977880bc25fe6afe3a7fd941f", 16)


def primary_powers(backend):
    """Evaluate N_E/H(x) in the original absolute model and check the four primary powers."""
    with gzip.open(CERTIFICATE,"rt") as stream:
        models=json.load(stream)["models"]
    model, = [r for r in models if (r["u"],r["v"])==(6,285)]
    binary=int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"],16)
    header=[int(model["binary_modulus_hex"],16),binary,int(model["constant_generator_hex"],16),
            int(model["certified_generator_hex"],16),NORM_COORDINATE,P,*PRIMES,1]
    # The logarithm relative to the supplied norm itself is one.
    text=" ".join(map(str,header+[1024,NORM_COORDINATE,1]))+"\n"
    subprocess.run([backend.resolve()],input=text,text=True,check=True)


def verified_model():
    u,v = 6,285
    labels,index,children,pull,source,compact = model(u,v)
    scalars,mul,squares,inv,_ = scalar_table()
    size = len(labels)
    poles = [int(x) for x in children[-1]]
    require((size,len(pull),len(source),poles)==(524800,262656,698704,[618,619]),"wrong 285 matrix")
    sqrt = np.argsort(squares)
    real_roots = sqrt[labels[poles]]
    require(all((squares[t]^t)==v for t in real_roots) and len(set(real_roots))==2,
            "incorrect real poles")
    # Recover the complete monic compact polynomial from its three projective
    # root labels, keeping nonreal conjugate pairs and repeated real roots.
    l0,l1 = (labels[compact[:,j]] for j in (0,1))
    tr = l0//Q
    real = tr==0
    require(np.all(l0[~real]==l1[~real]) and np.all(l1[real]<Q),"bad quadratic orbit grouping")
    a,b = sqrt[l0%Q],sqrt[l1%Q]
    lin = np.where(real,a^b,tr)
    con = np.where(real,mul[a,b],l0%Q)
    center,radius = source//Q,source%Q
    require(np.all(squares[center]!=radius),"degenerate source circle")
    finite = center!=0
    require(np.all(compact[~finite,2]==size) and np.all(labels[compact[finite,2]]<Q),"bad third root")
    b,d = center[finite],radius[finite]
    last = sqrt[labels[compact[finite,2]]]
    n,t = con[finite],lin[finite]
    require(np.all(mul[b,mul[n,last]]==(mul[u,b]^mul[v,d])) and
            np.all(mul[b,n^mul[t,last]]==(u^mul[b,v]^d)) and
            np.all(mul[b,t^last]==(b^d)) and np.all(con[~finite]==v) and
            np.all(lin[~finite]==(1^mul[u,inv[radius[~finite]]])),"compact polynomial mismatch")
    print(f"Verified {size} labels, {len(pull)} pullbacks and all {len(source)} split compact polynomials. "
          f"Real pole labels {poles} have distinct roots {real_roots.tolist()}.",flush=True)
    return index,children,pull,source,compact,mul


def initial_moments(index,children,pull,source,compact,mul):
    """Direct action on the sparse right-hand side, including true circle multiplicities."""
    n = len(children)-1
    rng = np.random.default_rng(660643)
    selected = rng.permutation(len(source))[:n-len(pull)-1]
    diag = rng.integers(1,P,n,dtype=np.int32).astype(np.int64)
    probe = np.random.default_rng(137).integers(0,P,n,dtype=np.int32).astype(np.int64)
    last, = np.flatnonzero(index==n-1)
    trace,norm = divmod(int(last),Q)
    pole_weight = np.count_nonzero(children[-1]==n-1)
    first = (pull==n-1).astype(np.int64)+Q*(pole_weight-np.sum(children[pull]==n-1,axis=1))
    b,d = np.divmod(source[selected],Q)
    circles = ((norm^mul[b,trace])==d).astype(np.int64)*(1+int(trace!=0))
    circles += Q*(pole_weight-np.sum(compact[selected]==n-1,axis=1))
    column = np.concatenate((first,circles,[0]))
    return [int(diag[-1]*probe[-1])%P,int(np.dot(probe,(column*diag*diag[-1])%P))%P]


def certify(work):
    args = verified_model()
    path = work/"moments-36871.bin"
    work.mkdir(parents=True,exist_ok=True)
    n = len(args[1])-1
    if path.exists():
        raw=path.read_bytes()
    else:
        raw=rank_moments(*args,2*n)
        tmp=path.with_suffix(".tmp")
        tmp.write_bytes(raw)
        tmp.replace(path)
    require(len(raw)==8*n,"incomplete pilot stream")
    sequence=np.frombuffer(raw,dtype="<u4")
    require(sequence.max()<P and sequence[:2].tolist()==initial_moments(*args),
            "noncanonical stream or incorrect initial operator moments")
    digest=hashlib.sha256(raw).hexdigest()
    # First determine the actual scalar degree even if this pilot is singular.
    coeff=half_gcd_minpoly(sequence.tolist(),P)
    receipt={"model":[6,285],"prime":P,"dimension":n,"moments":len(sequence),
             "moments_sha256":digest,"degree":len(coeff)-1,"constant":int(coeff[0])}
    full=(len(coeff)==n+1 and coeff[0]!=0)
    if full:
        checked=half_gcd_minpoly(sequence.tolist(),P,certify_rank=True)
        require(checked==coeff,"inconsistent independent half-GCD proof")
        packed=np.asarray(coeff,dtype="<u4").tobytes()
        receipt["recurrence_sha256"]=hashlib.sha256(packed).hexdigest()
    record=work/"rank-36871.json"
    record.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)
    require(full,"the chosen pilot did not certify full rank over 36871")
    published=json.loads((DATA/"degree-1229-height-two-285-rank.json").read_text())
    require(receipt==published,"the computed rank certificate differs from the published receipt")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare",action="store_true")
    mode.add_argument("--work-dir",type=Path)
    p.add_argument("--field-backend",type=Path,help="NTL check_1229_height_two_norm_bank executable")
    options=p.parse_args()
    if options.field_backend:
        primary_powers(options.field_backend)
    if options.prepare:
        print("Initial CPU moments:",initial_moments(*verified_model()),flush=True)
    else:
        certify(options.work_dir)
