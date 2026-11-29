"""Verify two height-five F4 Frobenius models for degree 1229 and count their split fibres."""
import argparse
from collections import Counter

from check_factor_base import irreducible, polynomial


MODELS = ((2935, 320), (1730, 1028))
Q = 256
N = 1229


def parent_parts(a, b, q=Q):
    """The coefficients of 1 and omega in A(X^q)+X B(X^q)."""
    return [polynomial(sum(1 << (q*i + offset) for offset, m in enumerate((a, b))
                           for i in range(6) if (m >> (2*i+bit)) & 1)) for bit in (0, 1)]


def model_field(a, b, q=Q):
    x = polynomial(2)
    p0, p1 = parent_parts(a, b, q)
    norm = p0**2 + p0*p1 + p1**2
    h = norm.gcd(x.pow_mod(1 << (2*N), norm) + x)
    f = h // h.gcd(x**4+x)
    if f.degree() != 2*N or not irreducible(f):
        raise ArithmeticError('missing irreducible binary model factor')
    d, inv, _ = p1.xgcd(f)
    omega = p0*inv % f
    if d != 1 or (omega**2+omega+1) % f != 0 or (p0+omega*p1) % f != 0:
        raise ArithmeticError('incorrect embedding of the quaternary coefficients')
    return f, omega


def fibre_counts(a, b, circles):
    import numpy as np

    size = Q**2
    order = size-1
    powers = [1]
    for _ in range(1, order):
        z = powers[-1] << 1
        powers.append(z ^ 0x1100b if z >= size else z)
    if len(set(powers)) != order or powers[-1] != 0x1100b >> 1:
        raise ArithmeticError('incorrect primitive element of the constant field')
    exp = np.array(powers, dtype=np.int32)
    log = np.zeros(size, dtype=np.int32)
    log[exp] = np.arange(order)
    x = np.arange(size, dtype=np.int32)
    def mul(u, v):
        return np.where((u == 0) | (v == 0), 0, exp[(log[u]+log[v]) % order])
    def power(e):
        return np.where(x == 0, 0, exp[(log[x]*e) % order])
    fourth = power(4)
    conjugate = power(Q)
    small = x[x == conjugate]
    w = exp[order//3]
    coefficients = (0, 1, w, w^1)
    def evaluate(mask):
        value = 0
        for j in reversed(range(6)):
            value = mul(value, x) ^ coefficients[(mask >> (2*j)) & 3]
        return value
    top = evaluate(a)
    bottom = evaluate(b)
    values = np.where(bottom == 0, size, np.where(top == 0, 0, exp[(log[top]-log[bottom]) % order]))
    lead_a = coefficients[(a >> 10) & 3]
    lead_b = coefficients[(b >> 10) & 3]
    infinity_image = size if lead_b == 0 else (exp[(log[lead_a]-log[lead_b]) % order] if lead_a else 0)
    fibre_size = np.bincount(values, minlength=size+1)
    fibre_size[infinity_image] += 1
    counts = Counter(map(int, fibre_size[x[x != conjugate]]))
    if any(n % 8 for n in counts.values()):
        raise ArithmeticError('a full-degree target orbit has incorrect size')
    spectrum = [counts[k]//8 for k in range(6)]
    if not circles:
        return spectrum, None

    # Exclude circles through a pole and compact polynomials of degree below six.
    good = x[bottom != 0]
    rvals = values[good]
    seen = np.zeros(size, dtype=bool)
    ordinary = orbits = 0
    for center in range(size):
        if seen[center]:
            continue
        other = center
        center_degree = 0
        while not seen[other]:
            seen[other] = True
            center_degree += 1
            other = fourth[other]
        c = conjugate[center]
        if bottom[center] == 0 or (lead_a ^ mul(c, lead_b)) == 0:
            continue
        radii = mul(good ^ center, rvals ^ c)
        sizes = np.bincount(radii, minlength=size)
        split = set(map(int, small[(small != 0) & (sizes[small] == 6)]))
        ordinary += center_degree*len(split)
        while split:
            s = min(split)
            while s in split:
                split.remove(s)
                for _ in range(center_degree):
                    s = fourth[s]
            orbits += 1
    return spectrum, (orbits, ordinary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--circles', action='store_true', help='enumerate split norm circles in both models')
    args = parser.parse_args()
    for a, b in MODELS:
        model_field(a, b)
        spectrum, counts = fibre_counts(a, b, args.circles)
        expected = {(2935, 320): ([3288, 2018, 2720, 0, 0, 134], (4619, 30392)),
                    (1730, 1028): ([2996, 3063, 1360, 678, 0, 63], (5228, 34912))}
        known_spectrum, known_circles = expected[a, b]
        if spectrum != known_spectrum or (args.circles and counts != known_circles):
            raise ArithmeticError(f'incorrect fibre or circle count for {(a, b)}: {spectrum}, {counts}')
        print(f'{(a,b)}: degree-{N} quaternary factor, orbit counts by fibre size {spectrum}, split circles {counts}.')


if __name__ == '__main__':
    main()
