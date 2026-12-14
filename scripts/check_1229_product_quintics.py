"""Verify the quintic pencils for the full degree-fourteen branch."""
import gzip
import subprocess
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from check_1229_hermitian_descent import bits, F, scalar_groups
from check_1229_product_septic import DATA, GROUP, Q, degree, require

CERT = DATA / "degree-1229-product-quintics.bin.gz"


def unpack(block, real):
    z = int.from_bytes(block, "big")
    b, t, s = (real[(z >> i) & 1023] for i in (0, 10, 20))
    a0 = bits(F.gen()*real[z >> 110])
    a = [(z >> i) & 1048575 for i in (90, 70, 50, 30)]
    return [a0, *a, bits(s), bits(t), bits(b)]


def verify_quintics(result, exponent, logs, backend, jobs):
    targets = sorted(p for p in result if degree(p) == 5)
    require(len(targets) == 210994 and all(p.bit_length() == 101 for p in targets),
            "wrong quintic list")
    with gzip.open(CERT, "rb") as stream:
        data = stream.read()
    require(len(data) == 15*len(targets), "wrong pencil count")
    real = sorted(scalar_groups()[1], key=bits)
    inputs = []
    for i, p in enumerate(targets):
        row = [p, *unpack(data[15*i:15*i+15], real)]
        inputs.append(" ".join(map(str, row))+"\n")

    def check(start):
        batch = inputs[start:start+512]
        out = subprocess.run([backend.resolve()], input="".join(batch), text=True,
                             stdout=subprocess.PIPE, check=True)
        require(int(out.stdout) == len(batch), "missing quintics")

    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(check, range(0, len(inputs), 512)))
    correction = 80*sum(result[p] for p in targets)
    shift = Q*(exponent+correction*(logs[2]+2*logs[3])) % GROUP
    require(correction == 87071520 and gcd(shift, GROUP) == 1, "nonprimitive multiplier")
    print(len(targets), correction, "quintics eliminated")
