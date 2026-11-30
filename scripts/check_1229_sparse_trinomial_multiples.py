"""Replay the search for degree-at-most-16384 trinomial multiples of every sparse support.

Build the adjacent source using C++17, -O3 -march=native -fopenmp, NTL and GMP.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from check_1229_projection_classes import support_table
from check_factor_base import DATA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,required=True)
    parser.add_argument("--threads",type=int,default=4)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    source = DATA/"degree-1229-irreducible-supports.csv.gz"
    if sha256(source.read_bytes()).hexdigest() != "3fae8083ff500c4641f5da3c794ee0f346884e37e1c1fbf9eec70c87d6c02d16":
        raise ValueError("incorrect irreducible-support archive")
    with TemporaryFile("w+") as stream:
        for u,v,w,_ in support_table():
            print(u,v,w,file=stream)
        stream.seek(0)
        out = subprocess.run([args.backend.resolve()],stdin=stream,stdout=subprocess.PIPE,text=True,
                             env={**os.environ,"OMP_NUM_THREADS":str(args.threads)},check=True).stdout
    if out != "rows 319583 bound 16384 candidates 0 matches 0 controls 64\n":
        raise ValueError(f"trinomial search differs from the published census: {out}")
    print(out,end="")


if __name__ == "__main__":
    main()
