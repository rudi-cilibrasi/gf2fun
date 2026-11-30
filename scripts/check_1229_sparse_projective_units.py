"""Test mixed powers of every pentanomial root and its translate against solved norms.

Compile the adjacent C++17 file with -O3 -march=native -fopenmp, NTL and GMP.
The sparse input is the common binary coordinate file exported by
check_1229_sparse_norm_prime_orbits.py --export-sparse. For the calibrated
banks, give the two files from check_1229_seroussi_complement_orbits.py or
supply its --generator executable. The full index needs about 10 GiB of RAM.
"""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_1229_height_two_norm_pairs import load_json, require, valid
from check_1229_seroussi_complement_orbits import banks
from check_1229_sparse_norm_prime_orbits import LINEAR, CUBIC, SPARSE
from check_degree_1229 import KNOWN

HEIGHT = 64


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True)
    parser.add_argument("--sparse", type=Path, required=True)
    parser.add_argument("--generator", type=Path)
    parser.add_argument("--signed-bank", type=Path)
    parser.add_argument("--cubic-bank", type=Path)
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--check-coordinates", action="store_true", help="check the embedding and mixed products only")
    args = parser.parse_args()
    if args.threads < 1 or bool(args.signed_bank) != bool(args.cubic_bank) or bool(args.generator) == bool(args.signed_bank):
        parser.error("give positive threads and either the generator or both calibrated banks")
    digest = load_json("degree-1229-sparse-norm-prime-orbits.json")["inputs"]["sparse_generator_coordinates_sha256"]
    require(valid(args.sparse,160*SPARSE,digest), "incorrect sparse coordinates")
    field, = [m for m in load_json("degree-1229-frobenius-models.json") if m["q"]==1024]
    anchor, = [z for z in load_json("degree-1229-height-two-gauss-bridge.json")["elements"] if z["name"]=="W0"]
    parameters = [int(field[name],16) for name in ("modulus_hex","period_hex")] + [KNOWN,int(anchor["power_basis_hex"],16)]
    os.environ["OMP_NUM_THREADS"] = str(args.threads)
    with TemporaryDirectory() as temp:
        linear, cubic = banks(args,Path(temp),field)
        cmd = [args.backend.resolve(),args.sparse,linear,cubic,str(HEIGHT)]
        if args.check_coordinates:
            cmd.append("--check-coordinates")
        out = subprocess.run(cmd,check=True,
                             input=" ".join(map(str,parameters))+"\n",text=True,stdout=subprocess.PIPE).stdout
    print(out,end="")
    if args.check_coordinates:
        return
    height_classes = sum(1 for a in range(-HEIGHT,HEIGHT+1) for b in range(-HEIGHT,HEIGHT+1)
                         if abs(a+b)<=HEIGHT and (a%2 or b%2))
    expected = SPARSE*height_classes
    fields = out.split()
    require(len(fields)==8 and fields[::2]==["probes","candidates","matches","planted"]
            and int(fields[1])==expected and int(fields[3])>=3 and fields[5:8]==["0","planted","3"],
            "incomplete search, genuine equality or incorrect controls")
    print(f"Compared {height_classes} exponent pairs on {SPARSE} sparse orbits with {LINEAR+CUBIC} calibrated norms.")


if __name__ == "__main__":
    main()
