"""Check orders of the four affine companions using balanced fractions."""
import json
import subprocess
import sys
from math import comb, gcd, prod

from flint import fmpz, fmpz_poly, fq_default_ctx, fq_default_poly_ctx

from check_1229_affine_norm_companions import ROWS, check_companions, support_mask
from check_degree_1229 import GROUP, KNOWN, N
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import X, mask_polynomial, require

# Candidate primes from factordb.com/api?query=2%5E(1229*e)-1, tested below.
PRIMES = {
    3: json.loads((DATA/'degree-1229-weighted-cubic-fibres.json').read_text())['relative_primes'][1:],
    5: [835721, 12228551, 7358012828098044765157181111],
    11: [3947333508148955890067191],
    15: [2359681, 3506120124229155394681],
    55: [1216711, 365553761, 4009870591, 1964521955599831],
}


def test_projection(backend, row, e):
    d, taps, exponent = row
    f = mask_polynomial(support_mask(taps))
    p = X.pow_mod(exponent, f)
    field = fq_default_ctx(2, e, 'u')
    modulus = sum(int(v) << i for i, v in enumerate(field.modulus()))
    factors = fq_default_poly_ctx(field)([field(int(c)) for c in p]).factor()[1]
    require(len(factors) == e and all(k == 1 and h.degree()*e == d for h, k in factors),
            "unexpected coefficient-field splitting")
    matrix = [c.to_list() for c in factors[0][0]]
    primes = PRIMES[e]
    order = (1 << (N*e))-1
    known = prod(primes)
    residual = order
    divisors = [N] + [l for l in range(2, e+1) if e % l == 0 and fmpz(l).is_prime()]
    for j in divisors:
        residual //= gcd(residual, (1 << (N*e//j))-1)
    require(all(fmpz(l).is_prime() for l in primes) and residual % known == 0,
            "incorrect primitive divisor list")
    require(len(set(primes)) == len(primes) and all(
        pow(2, N*e//j, l) != 1 for l in primes for j in divisors), "wrong prime order")
    residual //= known
    require(gcd(order//residual, residual) == 1, "overlapping factors")
    values = [e, *taps, modulus, d//e, *(v for col in zip(*matrix) for v in col),
              known, fmpz(residual), *primes]
    output = subprocess.check_output([backend], text=True, input=' '.join(map(str, values)))
    require(output.split() == [*map(str, primes), 'residual'], "missing power tests")
    print(d, e, "passed", flush=True)
    floor = 1 + 2*N*e*2**26
    if e == 3:
        receipt = json.loads((DATA/'degree-1229-weighted-cubic-fibres.json').read_text())
        progression = receipt['relative_progression']
        require(residual*known*7 == (GROUP+1)**2 + GROUP+2 and
                gcd(residual, progression['product']) == 1 and progression['log_block'] == 18,
                "cubic residual mismatch")
        floor = 1 + 6*N*2**36
    return known*floor


def count(d, e):
    limit = (N-1)//2
    size = d//e
    unrestricted = fmpz_poly([comb(h+size-1,h)**2 for h in range(limit+1)])
    reduced = (unrestricted * (1-fmpz_poly([0, 1]))**size).truncate(limit+1)
    return int(sum(reduced.pow_trunc(e, limit+1)))


def check(backend):
    check_companions()
    front = json.loads((DATA/'degree-1229-prime-pair-front.json').read_text())
    base = KNOWN*int(front['floor'])
    for row, e, bits, target in [(ROWS[2], 15, 1202, 2537), (ROWS[3], 2, 1330, 3214),
                                 (ROWS[0], 55, 976, 2078)]:
        d = row[0]
        require(d % e == 0 and gcd(d//e, (1 << (N*e))-1) == 1, "norm ambiguity")
        cosets = count(d, e)
        require(cosets.bit_length() == bits+1, "fraction count mismatch")
        gain = (GROUP+2)//3 if e == 2 else prod(
            test_projection(backend, row, j) for j in PRIMES if e % j == 0)
        lower = base*((1 << d)-1)*gain*cosets
        require(lower.bit_length() == target+1, "incorrect order estimate")
        print(f"d={d}: order exceeds 2^{target}", flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(f"usage: {sys.argv[0]} PATH_TO_COMPILED_BACKEND")
    check(sys.argv[1])
