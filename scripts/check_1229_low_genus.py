"""Check the genus-four gap and the two simple Jacobians in the degree-1229 Frobenius census.

Run with uv run --no-project --with python-flint python scripts/check_1229_low_genus.py.
"""

import json
from math import comb, gcd, isqrt

from flint import fmpz_poly, nmod_poly

from check_1229_frobenius_curves import ELLIPTIC_TAPS, closed_places, smooth_torus_points
from check_factor_base import DATA


def real_weil_coefficients(g, coefficients=(1,), traces=(0,)):
    """Append one real coefficient at a time, bounding the next Frobenius trace."""
    m = len(coefficients)
    prefix = [sum(coefficients[j]*comb(g-j, (i-j)//2)*2**((i-j)//2)
                  for j in range(i%2, min(i+1, m), 2)) for i in range(m+1)]
    trace_at_zero = -m*prefix[m]-sum(prefix[i]*traces[m-i] for i in range(1, m))
    radius = isqrt(4*g*g*2**m)
    bound = isqrt(comb(g, m)**2*8**m)
    lower = max(-bound, -((radius-trace_at_zero)//m))
    upper = min(bound, (trace_at_zero+radius)//m)
    for value in range(lower, upper+1):
        extended = coefficients+(value,)
        if m == g:
            yield extended
        else:
            yield from real_weil_coefficients(g, extended, traces+(trace_at_zero-m*value,))


def candidate_places(g):
    """Enumerate a superset of the possible closed-place vectors of genus g."""
    candidates = []
    for coefficients in real_weil_coefficients(g):
        weil = [0]*(2*g+1)
        for j, c in enumerate(coefficients):
            for k in range(g-j+1):
                weil[j+2*k] += c*comb(g-j, k)*2**k
        traces = [0]
        places = {}
        for m in range(1, 33):
            trace = -sum(weil[i]*traces[m-i] for i in range(1, min(2*g, m-1)+1))
            if m <= 2*g:
                trace -= m*weil[m]
            if trace**2 > 4*g**2*2**m:
                break
            traces.append(trace)
            count = 2**m+1-trace-sum(d*v for d, v in places.items() if m%d == 0)
            if count < 0 or count%m:
                break
            places[m] = count//m
        else:
            candidates.append(places)
    return candidates


def smooth_rational_boundary(rows):
    """Check the rational point of each toric boundary orbit for smoothness."""
    points = sorted((i, j) for j, mask in enumerate(rows)
                    for i in range(mask.bit_length()) if mask >> i & 1)
    hull = []
    for order in (points, reversed(points)):
        side = []
        for x, y in order:
            while len(side) >= 2:
                (a, b), (c, d) = side[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                side.pop()
            side.append((x, y))
        hull.extend(side[:-1])
    support = set(points)
    rational = 0
    for (u, v), (x, y) in zip(hull, hull[1:]+hull[:1]):
        length = gcd(x-u, y-v)
        a, b = (x-u)//length, (y-v)//length
        edge = [j for j in range(length+1) if (u+j*a, v+j*b) in support]
        next_layer = sum(a*(j-v)-b*(i-u) == 1 for i, j in support)
        if len(edge)%2 == 0 and (sum(edge)%2 or next_layer%2):
            rational += 1
    return rational


FOUR_TAPS = {(68, 136, 751), (409, 615, 683)}


def check_archive(curves):
    low = candidate_places(2)+candidate_places(3)
    candidates = low+candidate_places(4)
    if len(low) != 170 or len(candidates) != 1207:
        raise ArithmeticError("unexpected number of candidate Weil vectors")
    checked = 0
    last = 0
    for row in curves:
        if tuple(row["taps"]) == ELLIPTIC_TAPS:
            continue
        coefficients = row["coefficients"]
        boundary = smooth_rational_boundary(coefficients)
        left = low if row["q"] == 1024 and tuple(row["taps"]) in FOUR_TAPS else candidates
        torus = {}
        for m in range(1, 16):
            points = smooth_torus_points(coefficients, m)
            torus[m] = closed_places(points, torus, m)
            lower = torus[m] + (boundary if m == 1 else 0)
            left = [model for model in left if model[m] >= lower]
            if not left:
                break
        else:
            raise ArithmeticError(f"unexcluded genus for q={row['q']}, taps={row['taps']}")
        last = max(last, m)
        checked += 1
    if checked != 73:
        raise ArithmeticError("unexpected number of nonelliptic curves")
    print(f"Verified lower genus bounds for {checked} curves through extension degree {last}.")


def check_model(rows, taps, plane, transform):
    # Q(x,s) rewrites the five support exponents as i+68j.
    exponents = (0, *taps, 1229)
    original = [(e%68, e//68) for e in exponents]
    if len(rows)-1 != 18 or original[-1] != (5, 18):
        raise ArithmeticError("incorrect relative degree")
    # Reduce the archived F(x,x^4 s^15) modulo Q in F2[x,x^-1][s].
    top = 15*(len(rows)-1)
    coefficients = [set() for _ in range(top+1)]
    for j, row in enumerate(rows):
        coefficients[15*j] = {i+4*j for i in range(row.bit_length()) if row >> i & 1}
    for j in range(top, 17, -1):
        for power, k in original[:-1]:
            coefficients[j-18+k] ^= {i+power-5 for i in coefficients[j]}
    if any(coefficients[:18]):
        raise ArithmeticError("the plane model does not cover the archived equation")
    a, b, shift = transform
    support = {(a*i+b*j+shift, 3*i-j+3) for i, j in original}
    expected = {(i, j) for j, row in enumerate(plane) for i in range(row.bit_length()) if row >> i & 1}
    if abs(a+3*b) != 1 or support != expected:
        raise ArithmeticError("incorrect monomial substitution")


def check_jacobian(plane, rational_boundary, expected_counts, expected_weil, prime, divisor, multiple):
    counts = [smooth_torus_points(plane, m)+rational_boundary+2*(m%2 == 0) for m in range(1, 5)]
    if counts != expected_counts:
        raise ArithmeticError("incorrect projective counts")
    traces = [0]+[2**m+1-counts[m-1] for m in range(1, 5)]
    leading = [1]
    for m in range(1, 5):
        c, rem = divmod(-sum(leading[j]*traces[m-j] for j in range(m)), m)
        if rem:
            raise ArithmeticError("nonintegral Weil coefficient")
        leading.append(c)
    weil = [2**(4-i)*leading[i] for i in range(4)]+leading[::-1]
    if weil != expected_weil:
        raise ArithmeticError("incorrect Weil polynomial")
    variable = fmpz_poly([0, 1])
    jacobian_order = int(fmpz_poly(weil).resultant(variable**1229-1))
    if gcd(jacobian_order, 2**1229-1) != 1:
        raise ArithmeticError("Jacobian and multiplicative group orders share a divisor")
    x = nmod_poly([0, 1], prime)
    f = nmod_poly(weil, prime)
    if x.pow_mod(prime**8, f) != x or (x.pow_mod(prime**4, f)-x).gcd(f) != 1:
        raise ArithmeticError("reducible modular Weil polynomial")
    if multiple%divisor or divisor <= 57 or any(divisor%p == 0 for p in range(2, isqrt(divisor)+1)):
        raise ArithmeticError("invalid prime-order divisor")
    for i in range(1, 8):
        ratio = x.pow_mod(prime**i-1, f)
        if ratio.pow_mod(multiple, f) != 1 or ratio.pow_mod(multiple//divisor, f) == 1:
            raise ArithmeticError("invalid eigenvalue ratio order")


def main():
    curves = json.loads((DATA / "degree-1229-frobenius-curves.json").read_text())["curves"]
    models = {tuple(row["taps"]): row["coefficients"] for row in curves if row["q"] == 1024}
    quintic = [2, 18, 4, 1]
    sextic = [34, 0, 2, 9]
    check_model(models[(68, 136, 751)], (68, 136, 751), quintic, (-7, 2, 0))
    check_model(models[(409, 615, 683)], (409, 615, 683), sextic, (-4, 1, 3))
    check_jacobian(quintic, 2, [2, 6, 8, 14], [16, -8, 4, -2, 0, -1, 1, -1, 1], 11, 7321, 14642)
    check_jacobian(sextic, 4, [4, 8, 10, 20], [16, 8, 8, 4, 3, 2, 2, 1, 1], 67, 937, 20151122)
    print("Verified both genus-four models, their Weil polynomials, and geometric simplicity.")
    check_archive(curves)


if __name__ == "__main__":
    main()
