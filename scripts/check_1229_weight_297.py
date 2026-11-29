"""Verify the degree-1229 primitive weight bound of 297 with integer arithmetic."""

import json
from fractions import Fraction
from itertools import accumulate
from math import comb, isqrt
from pathlib import Path

from check_1229_signed_weight import autocorrelation, factor_capacities
from check_1229_weight_299 import D, FREQUENCY, N
from check_primitive_weight_bound import krawtchouk_row


LEVEL = 204
FREE = N - 1 - 2*D
PIVOT = 199
SCALE = 1 << 60
CHAR_SCALE = 1 << 600
DATA = Path(__file__).resolve().parents[1] / "data" / "degree-1229-weight-297-slices.json"


def local_bounds(maximum):
    capacities = factor_capacities(maximum)
    counts = {1: 2}
    budget = maximum
    totient_ratio = overlap_ratio = Fraction(1)
    for k in range(2, maximum + 1):
        count = (2**k - sum(j*v for j, v in counts.items() if k % j == 0)) // k
        counts[k] = count
        used = min(count, budget // k)
        totient_ratio *= Fraction(2**k, 2**k-1)**used
        overlap_ratio *= (1+Fraction(1, 2**(k+1)))**used
        budget -= used*k
        if budget < k+1:
            break
    if totient_ratio >= 4 or overlap_ratio >= 2:
        raise ArithmeticError("required-prime Euler product exceeds its bound")
    base = Fraction(4, LEVEL+3)
    bounds = []
    for degree, factors in enumerate(capacities):
        scaled = CHAR_SCALE * min(
            base,
            8 * base * Fraction(3**factors, 2**degree),
            64 * base**2 * Fraction(2**(factors+2*LEVEL), 2**(2*degree)),
        )
        bounds.append(-(-scaled.numerator // scaled.denominator))
    return bounds


def determining_windows(memory, limit):
    """Upper bound using disjoint middle windows and arbitrary padding to length 2m."""
    counts = [comb(D, w) << max(0, 2*memory-D) for w in range(limit+1)]
    for blocks in range(1, limit+2):
        length = min(2*memory, D//blocks)
        partial = list(accumulate(comb(length, r) for r in range(min(limit//blocks, length)+1)))
        multiplier = blocks << (2*memory-length)
        for w in range(D//memory, limit+1):
            value = partial[min(w//blocks, len(partial)-1)] - int(length >= memory)
            counts[w] = min(counts[w], value*multiplier)
    return counts


def charge_slices(mass, middle_amplitude):
    rows = json.loads(DATA.read_text())
    start = 297-PIVOT+1
    if len(rows) != FREE-start+1:
        raise ArithmeticError("incomplete central-weight slices")
    limit = 44
    kr = [krawtchouk_row(D, i, limit//2) for i in range(D+1)]
    tails = [krawtchouk_row(FREE, v, FREE) for v in range(FREE+1)]
    central = [comb(FREE, v) for v in range(FREE+1)]
    middle = [comb(D, w) for w in range(limit+1)]
    spectra = []
    principal = 0
    for y, row in enumerate(rows, start):
        if len(row) > limit//2+1 or any(type(b) is not int for b in row):
            raise ValueError("invalid slice")
        for i in range(297-y, PIVOT):
            if (i+y) % 2:
                a = sum(b*k for b, k in zip(row, kr[i]))
                if a*a < (PIVOT-i)*(SCALE*middle_amplitude[i])**2:
                    raise ArithmeticError(f"underestimated positive heavy score at {(i,y)}")
        if row:
            spec = [abs(autocorrelation(D, row, w)) for w in range(2*len(row)-1)]
        else:
            spec = []
        spec += [0]*(limit+1-len(spec))
        spectra.append(spec)
        principal += central[y]*spec[0]

    maximum = 2*LEVEL+1
    bounds = local_bounds(maximum)
    # For a fixed minimal recurrence degree, the only central statistic needed
    # for each of the two descriptions is the smallest possible central weight.
    descriptions = {}
    error = 0
    for m in range(1, maximum+1):
        if D//m > limit:
            continue
        vmin = FREE//m
        if vmin not in descriptions:
            descriptions[vmin] = [
                (max(abs(tails[v][y]) for v in range(vmin, FREE+1)),
                 sum(central[v]*abs(tails[v][y]) for v in range(vmin, FREE+1)))
                for y in range(start, FREE+1)
            ]
        maximum_coefficient = max(bounds[m-1], bounds[m])
        windows = determining_windows(m, limit)
        pad = max(0, 2*m-D-FREE)
        combined = [b << pad for b in middle]
        for spec, (peak, total) in zip(spectra, descriptions[vmin], strict=True):
            error += maximum_coefficient * sum(
                spec[w]*min(windows[w]*peak, combined[w]*total)
                for w in range(D//m, limit+1)
            )

    group = 2**N-1
    normalization = Fraction(N*2**(N-1), 2*group*2**FREE*mass*SCALE**2)
    return (normalization*principal*Fraction(4, LEVEL+3),
            normalization*error/CHAR_SCALE)


def check():
    group = 2**N-1
    mass = autocorrelation(D, FREQUENCY, 0)
    amplitude = [sum(g*k for g, k in zip(FREQUENCY, krawtchouk_row(D, i, len(FREQUENCY)-1)))
                 for i in range(D+1)]
    corr = [Fraction(autocorrelation(D, FREQUENCY, w), mass) for w in range(25)] + [Fraction(0)]
    main = PIVOT-Fraction(D, 2)+D*corr[1]/2
    signed_norm = 0
    for w, value in enumerate(corr):
        neighbors = w*corr[w-1] if w else 0
        if w+1 < len(corr):
            neighbors += (D-w)*corr[w+1]
        signed_norm += comb(D, w)*abs((PIVOT-Fraction(D, 2))*value+neighbors/2)
    field_error = Fraction(2**D*(1+isqrt(group))*2*D, group)*signed_norm
    # The 299-term calculation bounds the normalized failed-subgroup mass
    # by 0.31810/209. Charge a uniform cap plus its exact polynomial excess.
    cap = 40
    excess = sum(comb(D, i)*a*a*max(0, PIVOT-cap-i) for i, a in enumerate(amplitude))
    subgroup = cap*Fraction(31810, 100000*209) + Fraction(N*2**(N-1)*excess, group*2**D*mass)
    principal, character = charge_slices(mass, amplitude)
    score = main-field_error-subgroup-principal-character
    for name, value in (("main", main), ("field error", field_error), ("failed subgroups", subgroup),
                        ("sieve constant", principal), ("sieve characters", character), ("score", score)):
        print(f"{name:<18} {float(value):.8f}")
    if score <= Fraction(16,100):
        raise ArithmeticError("insufficient positive score")
    # Cap the contribution of one light polynomial and count the excess over
    # all supports with the prescribed zero block, including reducible ones.
    cap = amplitude[0]**2 >> 30
    excess = 0
    for i in range(PIVOT):
        extra = max(0, (PIVOT-i)*amplitude[i]**2-cap)
        central_choices = sum(comb(FREE, y) for y in range(1-i%2, min(FREE, 295-i)+1, 2))
        excess += comb(D, i)*extra*central_choices
    count = (score*mass*group/(2**D*N)-excess)/cap
    if count <= 2**649 or 2*count-2**FREE <= 2**650:
        raise ArithmeticError("capped ordinary count failed")
    print("More than 2^649 primitive polynomials have at most 297 terms with the fixed low end.")
    print("The two ends together give more than 2^650 distinct primitive polynomials.")


if __name__ == "__main__":
    check()
