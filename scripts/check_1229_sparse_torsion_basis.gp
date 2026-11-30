\\ Weil pairing of two sparse-power abscissae on y^2+y=x^3.
\\ Run gp -fq -s 256M scripts/check_1229_sparse_torsion_basis.gp.
n = 1229;
q = 2^n;
Q = q+1;
f = Mod(1,2)*(x^n+x^914+x^630+x^284+1);
h = subst(f,x,x^2+x+1);

halftrace(a) = {
  my(z=a);
  for(j=1,(n-1)/2,z=z^4+a);
  return(z);
};

checkbasis() = {
  my(S=ffgen(h,'s),r=S^2+S+1,w=S+halftrace(r));
  if(w^2+w!=1 || r^q!=r,error("quadratic extension"));
  my(E=ellinit([0,0,1,0,0],S),v=r^-315,P=[v,halftrace(v^3)]);
  my(A=elladd(E,P,[P[1]^2,P[2]^2]),B=[A[1]+1,A[2]+A[1]+w]);
  if(!ellisoncurve(E,B) || B[1]!=r^-599,error("second sparse abscissa"));
  if(ellmul(E,P,Q)!=[0] || ellmul(E,B,Q)!=[0],error("torsion basis"));

  my(W=ellweilpairing(E,P,B,Q),eta=v*(w+halftrace(1+1/v^2)));
  my(F=14921458432448378147396639454902301142300229903851);
  my(ps=[3,2459,F,Q/(3*2459*F)],digits=vector(2),indices=vector(3));
  if(vecprod(ps)!=Q || !vecmin(apply(isprime,ps)),error("circle factorization"));
  if(eta^Q!=1 || eta+1/eta!=v || W^Q!=1,error("torus lift"));
  for(i=1,#ps,
    if(W^(Q/ps[i])==1 || eta^(Q/ps[i])==1,error("missing generator component")));
  for(i=1,2,
    my(p=ps[i]);
    digits[i]=fflog(W^(Q/p),eta^(Q/p),p));
  for(j=1,3,
    my(z=W*eta^(j-2),index=1);
    for(i=1,#ps,if(z^(Q/ps[i])==1,index*=ps[i]));
    indices[j]=index);
  if(digits!=[2,2265] || indices!=[1,1,3],error("pairing component mismatch"));
  print("Verified full torsion basis and norm-one generators.");
};

iferr(checkbasis(),e,print(e);quit(1));
