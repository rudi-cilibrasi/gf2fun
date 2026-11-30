"""Enumerate bounded multiplicative relations between r and 1+r for each sparse root.

Build the adjacent C++17 checker with -O3 -march=native -fopenmp and NTL.
The Python stage uses the published pair of small logarithm digits of r and
1+r, and the backend checks every surviving pair in the original field.
"""
import argparse
import gzip
from math import gcd
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryFile

from check_1229_projection_classes import support_table
from check_1229_sparse_projective_logs import ARCHIVE, P, Q
from check_1229_sparse_norm_prime_orbits import require

HEIGHT = 131072


def kernel_basis(a, b, c, d):
    """A Gauss-reduced basis of the simultaneous p- and q-digit kernel."""
    if a:
        x, y = P, 0
        u, v = -b*pow(a,-1,P) % P, 1
    else:
        require(b, "the first congruence vanishes")
        x, y, u, v = 1, 0, 0, P
    left, right = (x*c+y*d)%Q, (u*c+v*d)%Q
    if left:
        k = -right*pow(left,-1,Q) % Q
        x, y, u, v = Q*x, Q*y, u+k*x, v+k*y
    else:
        require(right, "the second congruence vanishes")
        u, v = Q*u, Q*v
    while True:
        norm = x*x+y*y
        if norm > u*u+v*v:
            x, y, u, v = u, v, x, y
            norm = x*x+y*y
        nearest = (2*(x*u+y*v)+norm)//(2*norm)
        if nearest == 0:
            break
        u, v = u-nearest*x, v-nearest*y
    determinant = x*v-y*u
    require(abs(determinant)==P*Q, "wrong lattice determinant")
    if determinant < 0:
        u, v = -u, -v
    return x, y, u, v


def candidates(basis, height):
    """Intersect the lattice with 0<a<=H, |b|<=H, |a+b|<=H."""
    x, y, u, v = basis
    limit_j = height*(abs(x)+abs(y))//(P*Q)
    limit_i = height*(abs(u)+abs(v))//(P*Q)
    for j in range(-limit_j,limit_j+1):
        lo, hi = -limit_i, limit_i
        for t, w, lower, upper in ((x,j*u,1,height),(y,j*v,-height,height),
                                    (x+y,j*(u+v),-height,height)):
            if t < 0:
                t, w, lower, upper = -t, -w, -upper, -lower
            if t:
                lo = max(lo,-((w-lower)//t))
                hi = min(hi,(upper-w)//t)
            elif not lower <= w <= upper:
                hi = lo-1
                break
        for i in range(lo,hi+1):
            a, b = i*x+j*u, i*y+j*v
            if gcd(a,b) in (1,P,Q):
                yield a,b


def controls():
    height = 32
    for digits in [(1,3,1,3),(7,0,1,0),(0,1,0,1),(0,1,2,3),(2,3,3,5),(0,1,1,0)]:
        a,b,c,d = digits
        expected = {(i,j) for i in range(1,height+1) for j in range(-height,height+1)
                    if abs(i+j)<=height and gcd(i,j)==1 and
                    (a*i+b*j)%P==0 and (c*i+d*j)%Q==0}
        require(expected==set(candidates(kernel_basis(*digits),height)), "lattice enumeration failed")
    # A vanished p- or q-component can make a nonprimitive pair essential.
    for digits, required in [((1,0,1,3),(3*P,-P)), ((1,2,1,0),(2*Q,-Q))]:
        require(required in candidates(kernel_basis(*digits),HEIGHT), "lost a nonunit multiple")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,required=True)
    parser.add_argument("--threads",type=int,default=4)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    controls()
    records = struct.iter_unpack("<4H",gzip.decompress(ARCHIVE.read_bytes()))
    total = 0
    with TemporaryFile(mode="w+") as stream:
        for i,(digits, support) in enumerate(zip(records,support_table(),strict=True)):
            a,b,c,d = digits
            prefix = f"{i} {support[0]} {support[1]} {support[2]} "
            for x,y in candidates(kernel_basis(*digits),HEIGHT):
                require((a*x+b*y)%P==0 and (c*x+d*y)%Q==0, "spurious lattice point")
                stream.write(f"{prefix}{x} {y}\n")
                total += 1
        stream.seek(0)
        result = subprocess.run([args.backend.resolve()],stdin=stream,stdout=subprocess.PIPE,text=True,
                                env={**os.environ,"OMP_NUM_THREADS":str(args.threads)},check=True)
    print(result.stdout,end="",flush=True)
    require(total == 2_910_374 and result.stdout == f"checked {total} relations 0\n",
            "the candidate count or exact relation census changed")


if __name__ == "__main__":
    main()
