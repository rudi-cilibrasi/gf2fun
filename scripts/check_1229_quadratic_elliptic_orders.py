"""Verify the 13 elliptic point orders, eight pairings and the signed conjugate census.

Build the adjacent C++17 source with -O3 -lntl, then pass --backend PATH.
An optional --gp PATH independently evaluates the eight original Weil pairings.
The cardinality and prime-sieve proof has its own checker.
"""
import argparse
import json
import subprocess
from math import gcd, prod
from pathlib import Path

from check_1229_quadratic_elliptic_cardinalities import cardinalities, SMALL_E0, SMALL_E1, PRIME_FLOOR
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate, mask_of


def pari_pairings(gp, field, inputs):
    # Use t=alpha+w in F_(2^(2n)). Write f(t+w)=a(t)+b(t)w, so that
    # the binary modulus is a^2+ab+b^2 and w=a/b in this coordinate.
    mask = mask_of(field)
    a=b=0
    for j in range(mask.bit_length()-1,-1,-1):
        a,b=((a<<1)^b^((mask>>j)&1)),((b<<1)^a^b)
    p,q=polynomial(a),polynomial(b)
    ext=p*p+p*q+q*q
    div,inv,_=q.xgcd(ext)
    require(div.is_one() and ext.degree()==2*N,"invalid absolute quadratic extension")
    omega=p*inv%ext
    require((omega*omega+omega+1)%ext==0 and
            field.compose_mod(polynomial(2)+omega,ext)==0,"incorrect field inclusions")
    lines = [
        "default(parisizemax,512*1024^2);",
        f"t=ffgen(Mod(1,2)*Pol(binary({mask_of(ext)})),'t);",
        f"w=subst(Pol(binary({mask_of(omega)})),x,t);a=t+w;",
        "value(z)=subst(Pol(binary(z)),x,a);",
        "E=ellinit([0,0,1,0,0],t);"
    ]
    for ident,x,y,h,za,zb in inputs:
        lines.append(f"P=[value({x}),value({y})];Q=[P[1]+1,P[2]+P[1]+w];"
                     f"z=ellweilpairing(E,P,Q,{h});print({ident},\" \",z==value({za})+w*value({zb}));")
    gp_run=subprocess.run([gp,"-qf"],input="\n".join(lines)+"\n",text=True,capture_output=True,check=True)
    require(gp_run.stdout.splitlines()==[f"{i} 1" for i,*_ in inputs],
            f"PARI pairing mismatch: {gp_run.stdout} {gp_run.stderr[-500:]}")
    print("PARI independently reproduced all eight Weil pairings in the absolute degree-2458 field.")


def main(backend,gp):
    receipt=json.loads((DATA/"degree-1229-quadratic-elliptic-orders.json").read_text())
    genus=json.loads((DATA/"degree-1229-quadratic-mixed-genera.json").read_text())
    special=genus["census"]["1"]["irreducibles"]
    models={tuple(r["shape"]):r["model"] for r in genus["elliptic_models"]}
    record,=[r for r in json.loads((DATA/"degree-1229-frobenius-models.json").read_text()) if r["q"]==1024]
    f=polynomial(int(record["modulus_hex"],16))
    period=polynomial(int(record["period_hex"],16))
    circle=2**N+1
    circle_primes=json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    n0,n1=cardinalities()
    known=prod(SMALL_E0)
    require(receipt["ordinary_component_order"]==known and prod(circle_primes)==circle and
            n1==circle-(1<<615) and gcd(known,n0//known)==1 and known*PRIME_FLOOR>2**121,
            "incorrect curve orders")
    require(len(special)==len(receipt["rows"])==13,"incorrect number of models")
    words=[f"{mask_of(f)} {len(special)}"]
    expected=set()
    gp_inputs=[]
    for case,row in zip(special,receipt["rows"],strict=True):
        require(case["taps"]==row["canonical_taps"] and len(case["models"])==1,
                "different canonical taps or specialization")
        (shape,u,v,taps),=case["models"]
        d,s,t=shape
        kind,param,c,terms=models[tuple(shape)]
        ident=case["taps"][0]
        r=polynomial(int(row["root_hex"],16)); sparse=modulus(N,tuple(taps))
        require(sparse.compose_mod(r,f)==0 and coordinate(sparse).compose_mod(r,f)==period,
                "wrong oriented root or Gauss embedding")
        T=r.pow_mod(v,f);Y=r.pow_mod(u%GROUP,f);B=1+T.pow_mod(d,f)
        require(B!=0 and (Y*Y+B*Y+T.pow_mod(s%GROUP,f)+T.pow_mod(t%GROUP,f))%f==0,
                "wrong specialized quadratic")
        z=Y
        for power in terms:
            z+=T.pow_mod(power%GROUP,f)
        z=z*B.xgcd(f)[1]%f
        logs=row["small_logs"]
        if kind=="O":
            x=1+T.pow_mod(param%GROUP,f);y=(x*z+1)%f
            order,model_parameter=n0,c
            divisors=[4,*SMALL_E0[2:]]
            require(len(logs)==len(divisors)==4 and
                    all(gcd(e,p)==1 for e,p in zip(logs,divisors)),"nonunit ordinary component")
            exponent=sum(e*(known//p)*pow(known//p,-1,p) for e,p in zip(logs,divisors))%known
            require(exponent==row["component_logarithm"],"incorrect ordinary CRT")
            checks=logs
        else:
            x=(1+T).xgcd(f)[1]%f; y=z
            require(c==0 and x*T%f==(x+1),"incorrect multiplicative bridge")
            order,model_parameter=(n1 if param else circle),param
            divisors=([*SMALL_E1,n1//prod(SMALL_E1)] if param else circle_primes)
            checks=logs+[-1]*(len(divisors)-len(logs))
            require(len(logs)==(0 if param else 2) and row["index"] in (1,3),"incorrect supersingular data")
            if not param:
                za,zb=map(lambda v:int(v,16),row["pairing_hex"])
                require(all(0<=e<(1<<N) for e in (za,zb)),"noncanonical pairing coordinates")
                expected.add(("pairing",ident,za,zb))
                gp_inputs.append((ident,mask_of(x),mask_of(y),order//row["index"],za,zb))
        words.append(" ".join(map(str,[ident,kind,model_parameter,mask_of(x),mask_of(y),order,len(divisors),
                                        *(v for pair in zip(divisors,checks,strict=True) for v in pair)])))
        for p in divisors:
            expected.add(("component",ident,p,int(row.get("index",1)%p!=0)))
    for code in range(16):
        expected.add(("counts",code,receipt["sum_histogram"].get(str(code),0),
                      receipt["difference_histogram"].get(str(code),0)))
    run=subprocess.run([backend.resolve()],input="\n".join(words)+"\n",text=True,capture_output=True,check=True)
    observed=[(parts[0],*(int(v) for v in parts[1:])) for line in run.stdout.splitlines() if (parts:=line.split())]
    require(len(observed)==len(expected) and set(observed)==expected,"native receipt differs")
    k=8*N
    require(sum(receipt["sum_histogram"].values())==k*(k+1)//2 and
            sum(receipt["difference_histogram"].values())==k*k and
            receipt["difference_histogram"]["15"]==k,"incorrect census totals or repeated conjugates")
    print("Verified all 13 embedded elliptic points and the exact orders of the nine supersingular points.")
    print("The four ordinary points generate the known 70-bit component and have order above 2^121.")
    print("Four of the eight Weil pairings have order 2^1229+1 and four have one-third that order.")
    print(f"{receipt['sum_histogram']['0']:,} unordered sums and {receipt['difference_histogram']['0']:,} ordered differences generate the trace-zero curve group.")
    if gp:pari_pairings(gp,f,gp_inputs)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,required=True)
    parser.add_argument("--gp",nargs="?",const="gp",help="independently verify the pairing values with PARI/GP")
    args=parser.parse_args()
    main(args.backend,args.gp)
