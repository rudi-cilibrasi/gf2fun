"""Certify the new degree-1229 cofactor ideal classes in the twisted quartic.

Requires python-flint and PARI/GP. Use --gp PATH when gp is outside PATH.
The degree-eight order follows from the three relative norms. Only number
fields of degrees two and four need class-group certification.
"""
import argparse
import ast
from hashlib import sha256
from pathlib import Path
from math import gcd, lcm
import subprocess

from flint import fmpz_poly, fmpz_mod_poly_ctx

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def periods():
    """Construct the signed Gauss periods symbolically in Q(zeta_1229)."""
    n = N
    cyclotomic = fmpz_poly([1]*n)
    fourth = {pow(i, 4, n) for i in range(1,n)}
    cosets = [{a*2**j % n for a in fourth} for j in range(4)]
    require(len(set.union(*cosets)) == n-1 and all(len(s) == 307 for s in cosets),
            "incorrect fourth-power cosets")
    eta = [fmpz_poly([int(i in s) for i in range(n)]) for s in cosets]
    tau = eta[0]-eta[1]+eta[2]-eta[3]
    delta = eta[0]-eta[2]
    require((tau*tau-n) % cyclotomic == 0 and
            (2*delta*delta+n-35*tau) % cyclotomic == 0,
            "incorrect cyclotomic Gauss-period identities")
    sqrt2 = pow(2, (n+1)//2, GROUP)
    t = int(tau(2)) % GROUP
    z = sqrt2*int(delta(2)) % GROUP
    require(sqrt2*sqrt2 % GROUP == 2 and (z*z+n-35*t) % GROUP == 0 and
            gcd(2*35*n*z, GROUP) == 1, "incorrect modular embedding")
    return sqrt2, t, z, int(eta[0](2)) % COFACTOR


def class_table(gp, export, grid):
    sqrt2, tau, z, original_root = periods()
    d = [*PRIMES, COFACTOR, GROUP]
    twisted = [z % m for m in d]
    conjugate = [2*tau*pow(z,-1,m) % m for m in d]
    real = (sqrt2-tau) % COFACTOR
    program = f"""
P=x^4+2458*x^2+4916; B=bnfinit(P,1); D={d};
print([bnfcertify(B),B.cyc==[1686],B.disc==2^6*1229^3,B.index==4900]);
check(T)=vector(#D,j,idealhnf(B,D[j],Mod(x-T[j],P)));
ids=check({twisted}); others=check({conjugate});
print(vector(#D,j,idealnorm(B,ids[j])==D[j] && idealnorm(B,others[j])==D[j]));
print(vector(#D,j,bnfisprincipal(B,ids[j],0)[1]));
print(vector(#D,j,bnfisprincipal(B,others[j],0)[1]));
target=idealmul(B,ids[5],others[5]); first=bnfisprincipal(B,target,3);
relation=bnfisprincipal(B,idealpow(B,B.gen[1],1686),3); e=281*first[1][1]/1686;
alpha=nfbasistoalg(B,first[2])^281*nfbasistoalg(B,relation[2])^e;
bar(z)=Mod(subst(lift(z),x,-x),P);
nrm=D[5]^281; u=alpha*bar(alpha)/nrm; tr=nfelttrace(B,u)/2;
v=if(issquare(tr+2,&sq),(1+u)/sq,(u-1)/sqrtint(tr-2)); pi0=alpha/v;
print([v^2==u,pi0*bar(pi0)==nrm,idealhnf(B,pi0)==idealpow(B,target,281)]);
pol=lift(pi0); pol=if(pollead(pol)<0,-pol,pol);
den=lcm(vector(4,j,denominator(polcoeff(pol,j-1)))); a=Vecrev(den*pol);
print(den); for(j=1,#a,print(if(a[j]<0,"-",""),Strprintf("%x",abs(a[j]))));
R=bnfinit(x^2-1229,1); print([bnfcertify(R),R.cyc==[3]]);
V=x^4-2462*x^2+1505529; B=bnfinit(V,1); C={COFACTOR};
T=idealhnf(B,C,Mod(x-{real},V));
print([bnfcertify(B),B.cyc==[3],B.index==19632,idealnorm(B,T)==C,bnfisprincipal(B,T,0)==[0]~]);
P=x^4+x^3+154*x^2-5300*x+28243; B=bnfinit(P,1); id0=idealhnf(B,C,Mod(x-{original_root},P));
print([bnfcertify(B),B.cyc==[75],B.disc==1229^3,idealnorm(B,id0)==C,75/gcd(75,bnfisprincipal(B,id0,0)[1])==25]);
quit
"""
    process = subprocess.run([gp, "-fq", "-s", "256M"], input=program, text=True,
                             capture_output=True, check=True)
    require(not process.stderr.strip(), process.stderr.strip())
    lines = process.stdout.splitlines()
    require(len(lines) == 13, "incorrect number of PARI certificate rows")
    kin, norms, classes, conjugates, lift_checks = map(ast.literal_eval, lines[:5])
    denominator = int(lines[5])
    coefficient_text = "\n".join(lines[6:10])+"\n"
    coeffs = [int(a,16) for a in lines[6:10]]
    quadratic, biquadratic, old = map(ast.literal_eval, lines[10:])
    require(lift_checks == [1,1,1] and denominator == 70 and
            sha256(coefficient_text.encode()).hexdigest() ==
            "0e4d77aeae9b8ccaebdfbf26b389e9c65266d60f0108b2c4d366f841f71a7282",
            "incorrect minimal Weil integer")
    numerator = fmpz_poly(coeffs)
    conjugated = fmpz_poly([a*(-1)**i for i,a in enumerate(coeffs)])
    field_polynomial = fmpz_poly([4*N,0,2*N,0,1])
    require(numerator*conjugated % field_polynomial == denominator**2*COFACTOR**281,
            "independent quartic norm evaluation failed")
    if export:
        export.write_text(str(denominator)+"\n"+coefficient_text)
    require(kin == [1]*4 and norms == [1]*6 and quadratic == [1,1] and
            biquadratic == [1]*5 and old == [1]*5, "field or oriented-ideal certification failed")
    original = [1386,310,1628,876,858,0]
    rotated = [960,1256,298,906,1638,0]
    require(any(gcd(k,1686)==1 and [k*a % 1686 for a in original+rotated] == classes+conjugates
                for k in range(1,1686)), "class coordinates disagree up to a common generator")
    order = lambda a: 1686//gcd(1686,a)
    require(order(classes[-2]) == order(classes[-2]+conjugates[-2]) == 281 and
            all(a % 281 for a in classes[:-1]) and sum(classes[:-1]) % 1686 == 0,
            "incorrect twisted class orders")
    print("Twisted quartic class number 1686. Both the cofactor ideal and its product with an adjacent conjugate have order 281.")
    require(lcm(281,25) == 7025 and pow(2,614,1229)==1228,
            "incorrect combined order or Frobenius at two")
    print("The cofactor has oriented class order 7025 in the degree-eight compositum.")
    values = []
    for point in (z, conjugate[-1], -z, -conjugate[-1]):
        value = sum(a*pow(point,i,GROUP) for i,a in enumerate(coeffs))
        values.append(value*pow(denominator,-1,GROUP) % GROUP)
    require([gcd(a,GROUP) for a in values] == [COFACTOR,COFACTOR,1,1],
            "incorrect oriented zeros")
    first, second = values[2:]
    exponent = 2*N*lcm(*range(1,31))
    for a in (first,second,first*pow(second,-1,GROUP)):
        require(gcd(pow(a,exponent,GROUP)-1,GROUP) == PRIMES[0]*PRIMES[1],
                "unexpected factor in the two unit conjugates or their ratio")
    print("The three scalar tests recovered exactly 36871 and 46703 from the full Mersenne number.")
    if grid:
        relation_grid(pow(first,exponent,COFACTOR),pow(second,exponent,COFACTOR))



def relation_grid(u,v):
    """Test every signed relation in the two nonzero values on an 8192-square."""
    bound = 8192
    def powers(a):
        out = []
        value = 1
        for _ in range(bound):
            value = value*a % COFACTOR
            out.append(value)
        return out

    ring = fmpz_mod_poly_ctx(COFACTOR)
    factors = [ring([-x,1]) for x in powers(u)]
    while len(factors)>1:
        factors = [a*b for a,b in zip(factors[::2],factors[1::2],strict=True)]
    f, = factors
    positive = powers(v)
    residue = int(f(1))
    for x in positive:
        residue = residue*(1-x) % COFACTOR
    for batch in (positive,powers(pow(v,-1,COFACTOR))):
        for value in f.multipoint_evaluate(batch):
            residue = residue*int(value) % COFACTOR
    require(gcd(residue,COFACTOR)==1,"a bounded multiplicative relation split the cofactor")
    print("All nonzero signed exponent pairs of height at most 8192 are excluded at every prime of C.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--export",type=Path,help="write the decimal denominator and four signed hex numerators")
    parser.add_argument("--grid",action="store_true",help="run the full 8192-by-8192 signed relation search")
    args = parser.parse_args()
    class_table(args.gp,args.export,args.grid)
