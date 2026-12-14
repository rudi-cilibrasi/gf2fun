"""Signed Frobenius quotients of 23 degree-57 norms per root.

Use python-flint. Add --derivative to recompute the two expensive
multipoint evaluations instead of just checking the stored gcds.
"""
import argparse
from itertools import combinations
import json
from math import gcd

from flint import fmpz_mod_poly_ctx

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_norm_height import sparse_root
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


RESIDUES = {
    "product": int(
        "152314334193492034257371417911220299293142928128846520563898243492073929"
        "889981822386037596902712647962151651754313722964509054696287168182834996"
        "012883724937084557628974722916012260735577770354969367831893726183623253"
        "86870865560086477346665915816178024700979404056087237717408519890706"
    ),
    "seroussi": int(
        "493608401768517817180015955588526553933150812820236709286974695857109451"
        "365947360289046913040671106525878595934560179870930814702400568789341444"
        "678928213862469590519612726024959352337285255966844976770951779134115478"
        "12841411775571833783519633035189864532298526773265002100965839906777"
    ),
}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def offsets(rows, root, field, logs):
    g = polynomial(2)
    seen = set()
    result = [0]
    for index, numerator, denominator in rows:
        shift, j = divmod(index, N)
        s = 149 * shift
        u, v = (polynomial(int(h, 16)) for h in (numerator, denominator))
        require((u.degree(), v.degree()) == (40, 60) and u.gcd(v) == 1, "cofactors")
        value = root.pow_mod(1 << j, field) * g.pow_mod(s, field) * v % field
        parent, remainder = divmod(value, u)
        require(remainder == 0 and parent.degree() == 1140 and irreducible(parent),
                "invalid irreducible norm")
        seen.add(mask_of(parent))
        e = -s
        for part, sign in ((u, 1), (v, -1)):
            for f, multiplicity in part.factor()[1]:
                exponent = logs[mask_of(f)]
                require(g.pow_mod(exponent, field) == f, "incorrect base logarithm")
                e += sign * int(multiplicity) * exponent
        result.append(e * pow(2, -j, GROUP) % GROUP)
    require(len(seen) == len(rows) == 23, "repeated norm")
    require(all(gcd(a-b, GROUP) == 1 for a, b in combinations(result, 2)), "offset collision")
    return result


def projections(name, root, field, exponents, orbits):
    g = polynomial(2)
    data = json.loads((DATA / "degree-1229-three-prime-logarithms.json").read_text())
    x = data["roots"][name]["logarithm_modulo_product"]
    failures = []
    for p in PRIMES[:3]:
        h = g.pow_mod(GROUP//p, field)
        require(h != 1 and h.pow_mod(x % p, field) == root.pow_mod(GROUP//p, field),
                "incorrect sparse projection")
        y = [(x-e) % p for e in exponents]
        require(0 not in y, "single failure")
        powers = [sign * pow(2, j, p) % p for sign in (1, -1) for j in range(N)]
        if p == PRIMES[2]:
            before = len(orbits)
            orbits.update(pow(a, 2*N, p) for a in y)
            for a, b in combinations(y, 2):
                orbits.update(pow((a-d*b) % p, 2*N, p) for d in powers)
            require(0 not in orbits and len(orbits) - before == 678432, "orbit collision")
        else:
            failures.append({(i, j, k) for i, j in combinations(range(len(y)), 2)
                             for k, d in enumerate(powers) if (y[i]-d*y[j]) % p == 0})
    p = PRIMES[3]
    h = g.pow_mod(GROUP//p, field)
    w = root.pow_mod(GROUP//p, field)
    require(h != 1, "trivial fourth base")
    projected = [w * h.pow_mod(-e % p, field) % field for e in exponents]
    targets = {mask_of(a) for a in projected}
    require(len(targets) == 24 and 1 not in targets, "fourth projection")
    for a in projected:
        for b in (a, a.pow_mod(p-1, field)):
            for j in range(N):
                if j or b != a:
                    require(b not in projected, "fourth orbit collision")
                b = b*b % field
    counts = tuple(map(len, failures))
    require(counts == ((20, 18) if name == "product" else (19, 15))
            and failures[0].isdisjoint(failures[1]), "small-prime failures")
    print(name, "small primes", counts, "third and fourth projections separated", flush=True)


def derivative(exponents):
    inverses = [pow(1-sign*(1 << j), -1, COFACTOR) for j in range(N)
                for sign in (1, -1) if j or sign < 0]
    nodes = [a % COFACTOR for a in exponents]
    for a, b in combinations(exponents, 2):
        nodes.extend((b+(a-b)*i) % COFACTOR for i in inverses)
    require(len(nodes) == 678156, "node count")
    ring = fmpz_mod_poly_ctx(COFACTOR)
    level = [ring([-y, 1]) for y in nodes]
    while len(level) > 1:
        tail = level[-1:] if len(level) % 2 else []
        level = [a*b for a, b in zip(level[::2], level[1::2])] + tail
    value = 1
    for term in level[0].derivative().multipoint_evaluate(nodes):
        value = value * int(term) % COFACTOR
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--derivative", action="store_true")
    args = parser.parse_args()
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    field = polynomial(int(model["modulus_hex"], 16))
    require(field.degree() == N and irreducible(field), "invalid field")
    logs = full_logarithms()
    rows = json.loads((DATA / "degree-1229-norm-orbits.json").read_text())
    require(24 + 276 * 2458 == 678432 and COFACTOR < 2**(14*70), "orbit bounds")
    require(GROUP == KNOWN * COFACTOR and KNOWN > 2**286, "order bounds")
    for k, bits in ((2, 757), (3, 914), (5, 1040), (13, 1156)):
        require(GROUP**k > COFACTOR << (k*bits), "order statistic")
    orbits = set()
    for name in ("product", "seroussi"):
        root = sparse_root(name, field)
        exponents = offsets(rows[name], root, field, logs)
        projections(name, root, field, exponents, orbits)
        residue = RESIDUES[name]
        require(gcd(residue, COFACTOR) == 1, "nonunit derivative product")
        if args.derivative:
            require(derivative(exponents) == residue, "wrong derivative product")
    require(len(orbits) * 2458 == 3335171712 and
            (len(orbits)-72-26)*2458 == 3334930828, "total counts")


if __name__ == "__main__":
    main()
