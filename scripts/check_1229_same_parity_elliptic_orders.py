"""Reconstruct 18 elliptic specializations and check their orders and pairings.

Requires python-flint and PARI/GP. The projective-order prime certificates
and the trace-minus-one progression sieve have separate public replays.
"""
import argparse
import json
import subprocess
from collections import Counter
from math import gcd, prod

from check_1229_quadratic_elliptic_cardinalities import SMALL_E0, cardinalities
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate, mask_of


def read(name):
    return json.loads((DATA / name).read_text())


def inv(x, field):
    divisor, coefficient, _ = x.xgcd(field)
    require(divisor.is_one(), "singular chart denominator")
    return coefficient % field


def embedded(mask, taps, field, period):
    r = polynomial(int(mask, 16))
    sparse = modulus(N, tuple(taps))
    require(sparse.compose_mod(r, field) == 0 and coordinate(sparse).compose_mod(r, field) == period,
            "incorrect root or Gauss embedding")
    return r


def chart(r, shape, u, v, field):
    d, s, t = shape
    T, Y = r.pow_mod(v, field), r.pow_mod(u % GROUP, field)
    B = 1 + T.pow_mod(d, field)
    require((Y*Y + B*Y + T.pow_mod(s % GROUP, field) + T.pow_mod(t % GROUP, field)) % field == 0,
            "incorrect quadratic specialization")
    z = Y * inv(B, field) % field
    if t == s + 2*d or shape == [2, -3, 3]:
        x = inv(T, field)
        if t == s + 2*d:
            j = (-s // 3).bit_length() - 1
            require(s == -3 * 2**j, "incorrect reduced cubic pole")
            y = z.pow_mod(1 << ((-j) % N), field)
        else:
            y = z + inv(x + 1, field)
        require(gcd(v, GROUP) == 1 and (y*y + y + x**3) % field == 0, "bad supersingular chart")
        return "eS", x, y
    D = (T*T + T + 1) % field
    if shape == [3, 1, 3]:
        x, c = (D*z + 1) % field, 0
        y = ((x + 1)*T + 1) % field
    elif shape == [3, 0, 2]:
        x, c = D*z % field, 1
        y = (x*T + 1) % field
    else:
        require(shape == [3, -1, 7], "unknown ordinary chart")
        x, c = T, 0
        y = (T*(z + T*inv(D, field)) + 1) % field
    require((y*y + x*y + x**3 + c*x*x + 1) % field == 0, "bad ordinary chart")
    return ("eO", "eT")[c], x, y


def point(x, y):
    return f"[val({mask_of(x)}),val({mask_of(y)})]"


def reference(field, period):
    ref, = [entry for entry in read("degree-1229-quadratic-elliptic-orders.json")["rows"]
            if entry["canonical_taps"][0] == 147]
    r = embedded(ref["root_hex"], [516, 1057, 1082], field, period)
    T = r.pow_mod(172, field)
    ti = inv(T, field)
    x = 1 + ti
    z = ((r.pow_mod(25, field) + ti**3 + ti) * inv(1 + T, field)) % field
    return point(x, (x*z + 1) % field)


def run(gp, twist_sieve):
    data = read("degree-1229-same-parity-elliptic-orders.json")
    census = read("degree-1229-quadratic-elliptic-shapes.json")["irreducibles"]
    model, = [m for m in read("degree-1229-frobenius-models.json") if m["q"] == 1024]
    field = polynomial(int(model["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    primes = read("degree-2458-projective-orders.json")["relative_primes"]
    n0, _ = cardinalities()
    Q = GROUP + 2
    nt = 2*Q - n0
    factors = [4, *SMALL_E0[2:]]
    L = prod(factors)
    pair = data["twist_pairing"]
    p = pair["prime"]
    small = 2 * 2459 * p**2
    R, remainder = divmod(nt, small)
    require(prod(set(primes)) == prod(primes) == Q and gcd(n0//L, L) == 1 and p == 36871
            and not remainder and gcd(R, small*GROUP) == 1 and gcd(nt, GROUP) == p,
            "incorrect group orders")
    special = [v for row in census for v in row["models"]]
    require(len(census) == 17 and len(special) == len(data["rows"]) == 18,
            "incorrect number of specializations")
    head = [
        f"a=ffgen(Mod(1,2)*Pol(binary({mask_of(field)})),'a);",
        "val(m)=subst(Pol(binary(m)),x,a);",
        'must(t)={if(!t,error("failed elliptic identity"));};',
        "eS=ellinit([0,0,1,0,0],a);eO=ellinit([1,0,0,0,1],a);eT=ellinit([1,1,0,0,1],a);",
        f"Q={Q};ps={primes};nt={nt};nO={n0};L={L};p={p};G=2^{N}-1;",
        "idx(P)={must(ellisoncurve(eS,P)&&ellmul(eS,P,Q)==[0]);"
        "prod(i=1,#ps,if(ellmul(eS,P,Q/ps[i])==[0],ps[i],1))};",
        "piP(P)=[P[1]^2,P[2]^2];",
    ]
    require(Counter(row["literal_index"] for row in data["rows"]) == {1:11,3:7}
            and Counter(row["marked_index"] for row in data["rows"] if "marked_index" in row) == {1:7,3:5},
            "incorrect elliptic index counts")
    tests = [f"refP={reference(field, period)};must(ellisoncurve(eO,refP));",
             f"for(i=1,4,must(ellmul(eO,refP,nO/{[2, *factors[1:]]}[i])!=[0]));"]
    for (shape, u, v, taps), row in zip(special, data["rows"], strict=True):
        require(row["oriented_taps"] == taps, "incorrect orientation in receipt")
        r = embedded(row["root_hex"], taps, field, period)
        curve, x, y = chart(r, shape, u, v, field)
        tests += [f"r=val({mask_of(r)});rr=r^3;yy=0*a;",
                  f"for(j=0,{(N-1)//2},yy+=rr;rr=rr^4);",
                  f"must(idx([r,yy])=={row['literal_index']});P={point(x,y)};"]
        if curve == "eS":
            index = row["marked_index"]
            require(index in (1, 3), "unexpected marked index")
            tests.append(f"must(idx(P)=={index});")
            if index == 3:
                tests += ["D=[0*a,0*a];A=elladd(eS,P,D);B=ellsub(eS,P,D);",
                          f"must(idx(A)==1&&idx(B)==1&&A[1]*B[1]==r^{v});"]
        elif curve == "eO":
            logs = row["old_reference_residues"]
            require(len(logs) == len(factors) and all(0 <= e < m for e,m in zip(logs,factors)),
                    "incorrect component residues")
            e = sum(k*(L//m)*pow(L//m,-1,m) for k,m in zip(logs,factors)) % L
            tests += [f"must(ellisoncurve(eO,P)&&ellmul(eO,P,nO)==[0]&&ellmul(eO,P,L)!=[0]);",
                      f"must(ellmul(eO,P,nO/L)==ellmul(eO,refP,{e}*(nO/L)));"]
            if taps[0] == 247:
                tests.append("firstP=P;firstR=r;")
            if taps[0] == 667:
                tests.append("must(firstR*r==1&&P==ellneg(eO,elladd(eO,firstP,[0*a,1+0*a])));")
        else:
            which = {450:"U",419:"V"}[taps[0]]
            even = int(row["even_order"])
            tests += ["must(ellisoncurve(eT,P)&&ellmul(eT,P,nt)==[0]);",
                      f"must((ellmul(eT,P,nt/2)!=[0])=={even});",
                      "must(ellmul(eT,P,nt/2459)!=[0]&&ellmul(eT,P,2*2459*p)!=[0]);",
                      f"{which}=ellmul(eT,P,nt/p^2);must(ellmul(eT,{which},p)==[0]);r{which}=r;"]
    su, sv = pair["self_frobenius"]
    c, d = pair["point_coefficients"]
    ru, rv = pair["sparse_projection_logs_to_joint"]
    joint = pair["joint"]
    tests += ["b=a^(G/p);must(b!=1&&b^p==1);",
              f"must(ellweilpairing(eT,U,piP(U),p)==b^{su}&&ellweilpairing(eT,V,piP(V),p)==b^{sv});",
              f"h=ellweilpairing(eT,U,V,p);must(h==b^{joint}&&h!=1);",
              f"must(elladd(eT,ellmul(eT,U,{c}),ellmul(eT,piP(U),{d}))==V);",
              f"must(rU^(G/p)==h^{ru}&&rV^(G/p)==h^{rv});"]
    source = "\n".join([*head, "verify()={", *tests, 'print("verified");', "};", "verify();"])
    result = subprocess.run([gp,"-qf","-s","80000000"],input=source+"\n",text=True,
                            check=True,capture_output=True)
    require(result.stdout.splitlines() == ["verified"] and "***" not in result.stderr,
            f"PARI replay failed: {result.stdout[-500:]} {result.stderr[-2000:]}")
    print("18 oriented roots from 17 pairs verified. Marked trace-zero indices: seven 1 and five 3.")
    print("The 18 literal abscissae have eleven full-order lifts and seven index-three lifts.")
    print("Verified four ordinary component logarithms, reciprocal order doubling and three Weil pairings.")
    print("Two sparse projections generate the full rational 36871-torsion; their field projections are powers 18573 and 18682 of the joint pairing.")
    k = data["twist_progression"]["log_block"]
    expected = data["twist_progression"]["product"]
    require(0 <= expected < R and gcd(R, expected) == 1 and gcd(R,2*N) == 1,
            "incorrect twist progression receipt")
    if twist_sieve:
        from batch_degree_1229 import block_product
        require(block_product(R, 2*N, k, method="lagrange") == expected,
                "twist cofactor progression failed")
        print(f"Every prime of the residual twist cofactor exceeds {1+2*N*(1<<(2*k)):,}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp", help="PARI/GP executable")
    parser.add_argument("--twist-sieve", action="store_true", help="also replay the block-product sieve on the ordinary twist")
    args = parser.parse_args()
    run(args.gp, args.twist_sieve)
