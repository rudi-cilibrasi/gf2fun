"""Check selectable norm products for the sparse root with taps 3,9,768.

Use --select J to recover a deterministic first-k selection in each of the
four parent classes, with the winning counts printed in the order k,l,u,v.
The all-16 and three-choice conclusions use both sets of second pencils.
"""
import argparse
from collections import Counter
from itertools import groupby
from math import comb, factorial, gcd, isqrt

from check_1229_quaternary_fibre_logs import NORM, require
from check_1229_weight99_mixed_places import load
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import modulus, polynomial


CLASSES = ((320, 1, 257), (288, -1, 257), (320, -256, 7), (288, 256, 7))


def allocations(limits):
    """Map each reachable offset to one tuple without enumerating parent subsets."""
    kmax, lmax, umax, vmax = limits
    low = {}
    for k in range(kmax+1):
        for l in range(lmax+1):
            low.setdefault(10*k - 9*l, (k, l))
    result = {}
    for u in range(umax+1):
        for v in range(vmax+1):
            shift = -2560*u + 2304*v
            for small, (k, l) in low.items():
                result.setdefault(small + shift, (k, l, u, v))
    return result


def bounded_logs(target, base, p, lo, hi, field):
    """Return all j in [lo,hi] for which base^j=target, using exact field keys."""
    stride = isqrt(hi-lo) + 1
    require(stride < p and base != 1, "baby steps repeat")
    baby = {}
    value = polynomial(1)
    for residue in range(stride):
        baby[bytes(map(int, value))] = residue
        value = value*base % field
    value = target*base.pow_mod(-lo % p, field) % field
    back = base.pow_mod(-stride % p, field)
    matches = []
    for start in range(lo, hi+1, stride):
        residue = baby.get(bytes(map(int, value)))
        if residue is not None and start+residue <= hi:
            matches.append(start+residue)
        value = value*back % field
    return matches


def known_failures(offset, step, lo, hi):
    model, = [m for m in load("quaternary-models") if m["id"] == 21149]
    field = polynomial(int(model["binary_modulus_hex"], 16))
    w = polynomial(2).pow_mod(NORM, field)
    g = polynomial(int(load("quaternary-anchor-bridge")["g_in_quaternary_hex"], 16))
    beta = polynomial(int(load("weight99-circle")["beta_hex"], 16)).compose_mod(g, field)
    require(modulus(N, (3, 9, 768)).compose_mod(beta, field) == 0, "wrong sparse root")
    failures = {}
    for p in (*PRIMES, COFACTOR):
        anchor_component = w.pow_mod(GROUP//p, field)
        root_component = beta.pow_mod(GROUP//p, field)
        require(root_component != 1 and anchor_component != 1, "root or anchor loses a known prime")
        target = root_component.pow_mod((1 << 41) % p, field)
        target = target*anchor_component.pow_mod(-offset % p, field) % field
        base = anchor_component.pow_mod(step % p, field)
        failures[p] = bounded_logs(target, base, p, lo, hi, field)
    require(not failures.pop(COFACTOR), "a terminal product has trivial cofactor projection")
    return failures


def summarize(name, choices, shift, offset, step, failures):
    keys = set(choices)
    ordered = sorted(keys)
    runs = ([j for _, j in group] for _, group in
            groupby(enumerate(ordered), lambda row: row[1]-row[0]))
    longest = max((len(run), run[0], run[-1]) for run in runs)
    lo, hi = ordered[0], ordered[-1]
    fixed_fail = {j: p for p, values in failures.items()
                  for x in values if (j := x-shift) in keys}
    common = {}
    for j in keys:
        divisor = gcd(offset + step*(j+shift), GROUP)
        if divisor > 1:
            common[j] = divisor
    require(all(gcd(d, COFACTOR) == 1 for d in common.values()),
            "sparse root and a product share their unknown component")
    print(f"{name}: {len(keys):,} attainable in [{lo},{hi}], longest interval {longest[1:]}.")
    print(f"  Known-prime failures (J, prime): {sorted(fixed_fail.items())}.")
    print(f"  Nonprimitive quotients with the sparse root (J, index): {sorted(common.items())}.")
    passed = len(keys) - len(fixed_fail)
    print(f"  Between {passed-13:,} and {passed:,} distinct primitive products.")
    if hi-lo < PRIMES[1]:
        multiplicities = Counter(j % PRIMES[0] for j in keys)
        pairs = comb(len(keys), 2) - sum(comb(n, 2) for n in multiplicities.values())
        root_clique = 1+len({j % PRIMES[0] for j in keys if j not in common})
        require((len(multiplicities), pairs, root_clique) == (36871, 755028381, 36870),
                "incorrect primitive-quotient counts")
    return (len(keys), lo, hi, longest, fixed_fail, common)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--select", type=int, metavar="J")
    parser.add_argument("--family", choices=("partial", "all-16", "three-choice"), default="partial",
                        help="family for --select; all three are verified")
    args = parser.parse_args()
    first = load("weight99-q256-halving")
    prior = load("weight99-mixed-places")
    row, = [r for r in prior["equations"] if r["j"] == 23]
    logs = prior["small_norm_logs"]
    a = int(first["known_log"])
    b = 1+int(logs["0x5"])
    require(int(logs["0x4"]) == 1 and a == (256*int(row["offset"])+16384*b) % GROUP,
            "first-round logarithm mismatch")
    require(gcd(b, GROUP) == 1, "pole logarithm is a nonunit")
    offset, step = 512*a, 8192*b
    limits = tuple(count for _, _, count in CLASSES)
    weights = tuple(256*d*e//8192 for d, e, _ in CLASSES)
    require(weights == (10, -9, -2560, 2304) and
            all(8192*j == 256*d*e for j, (d, e, _) in zip(weights, CLASSES)),
            "incorrect normalized pole exponent")
    all_parents = sum(j*n for j, n in zip(weights, limits))
    require(all_parents == -1535, "full standard pole shift changed")
    partial = allocations(limits)
    all_choices = allocations(tuple(2*n for n in limits))
    lo, hi = min(all_choices), max(all_choices)
    # Any cofactor prime dividing an offset difference would divide this factorial.
    require(gcd(factorial(hi-lo), COFACTOR) == 1, "a cofactor prime lies in the difference range")
    require(gcd(factorial(hi-lo), COFACTOR) == 1 and (1 << 68)**14 > COFACTOR,
            "cofactor may divide a difference or exceed the thirteen-prime bound")
    failures = known_failures(offset, step, lo, hi)
    p1, p2, p3, p4 = PRIMES
    require(failures == {p1: [-22978, 13893], p2: [-25046, 21657], p3: [], p4: []},
            "known-prime field census changed")
    floor = int(load("prime-pair-front")["extension"]["floor"])
    require((KNOWN//p2)*floor > 1 << 339 and KNOWN*floor > 1 << 354,
            "cofactor projection order bounds changed")
    base = (38860, -20233, 18698, (38788, -20161, 18626))
    for name, choices, shift, expected in (
            ("partial", partial, 0, (*base, {13893: p1}, {-1201: p1, -13691: p2})),
            ("all-16", partial, all_parents,
             (*base, {15428: p1}, {334: p1, -12156: p2})),
            ("three-choice", all_choices, 0,
             (77791, -40466, 37396, (77719, -40394, 37324),
              {-22978: p1, 13893: p1, -25046: p2, 21657: p2},
              {-38072: p1, -1201: p1, 35670: p1, -13691: p2, 33012: p2}))):
        require(summarize(name, choices, shift, offset, step, failures) == expected,
                f"{name} arithmetic changed")
        if args.select is not None and name == args.family:
            require(args.select in choices, f"J={args.select} is unattainable in {name}")
            counts = choices[args.select]
            print(f"  J={args.select}: k,l,u,v={counts}.")
            if name == "three-choice":
                for (d,e,n), c in zip(CLASSES, counts):
                    print(f"    Degree {d}, weight {e}: {c//2} alternative, "
                          f"{c%2} standard, {n-(c+1)//2} retained.")
    # Insert the sparse root into a full set of p1 representatives. The second
    # choice also avoids every known-prime failure, including the root's.
    clique = set(range(-10000, 26871)) - {-1201}
    for checked, values in ((False, clique), (True, (clique - {13893, 21657}) | {-15214})):
        require(values <= all_choices.keys() and
                all(len({j % p for j in values}) == len(values) for p in (p1, p2)) and
                all(gcd(offset+step*j, GROUP) == 1 for j in values),
                "a proposed clique quotient is imprimitive")
        if checked:
            require(all(values.isdisjoint(bad) for bad in failures.values()), "known-prime failure")
        require(len(values)+1 == p1-int(checked), "incorrect clique size after adjoining the root")
    print("The two three-choice cliques including the sparse root have sizes 36,871 and 36,870.")


if __name__ == "__main__":
    main()
