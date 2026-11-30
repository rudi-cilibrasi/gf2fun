"""Verify the finite code bound and the short additive-closure criterion."""
from fractions import Fraction
from math import comb, gcd, isqrt, lcm


def code_bound():
    n, d, theta, k = 1229, 550, 129, 6
    z0 = n-2*d
    b = [Fraction(1)]
    for i in range(k+1):
        b.append((theta*b[i] - (i*b[i-1] if i else 0)) / (n-i))
    assert min(b[:k+1]) > 0 and b[k+1] <= 0
    c = [(theta-z0)*x for x in b[:k+1]]
    c[k] = k*b[k-1]-z0*b[k]
    assert min(c) >= 0 and c[k] > 0
    # The extra K_(k+1) coefficient is (k+1)b[k] and is also positive.
    f_zero = sum(comb(n, i)*b[i]*c[i] for i in range(k+1))
    p_at_n = sum(comb(n, i)*b[i] for i in range(k+1))
    upper = (n-z0)*p_at_n**2/f_zero
    assert upper == Fraction(605414467921562746956306395136, 1668268128245)
    # Compute the full Fourier spectrum independently from Boolean character
    # sums on each Hamming sphere, including every distance in the excluded range.
    scale = lcm(*(x.denominator for x in b[:k+1]))
    coefficients = [int(scale*x) for x in b[:k+1]]
    spectrum = [0] * (2*k+2)
    for distance in range(n+1):
        values = [sum((-1)**j * comb(distance, j) * comb(n-distance, i-j)
                      for j in range(max(0, i+distance-n), min(i, distance)+1))
                  for i in range(2*k+2)]
        p_value = sum(x*y for x, y in zip(coefficients, values))
        f_value = (n-2*distance-z0)*p_value**2
        assert distance < d or f_value <= 0
        sphere_sum = comb(n, distance)*f_value
        for i, val in enumerate(values):
            spectrum[i] += sphere_sum*val
    assert all(x >= 0 for x in spectrum)
    assert spectrum[0] == 2**n * scale**2 * f_zero
    weights = [w for w in range(n+1) if w*(n-w) >= 275*(n-1)]
    assert weights == list(range(415, 815)) and len(weights)*upper < 2**68-1
    assert (1229-68)//4+2 == 292
    print(f"Distance-550 code bound {upper}; 400 weight classes force disjoint supports of weight ≤274.")


def signed_masks(order):
    m, w = order.bit_length(), order.bit_count()
    positive_size = m-w
    ring = (1 << m)-1
    width = (1 << positive_size)-1
    windows = [((width << i) | (width >> (m-i))) & ring for i in range(m)]
    positive = min(windows, key=lambda arc: (order & arc).bit_count())
    a, b = order & positive, (~order & ~positive) & ring
    t = a.bit_count()
    assert t == b.bit_count() and t*m <= w*(m-w)
    # Turn each negative interval [lo,hi) into its negative bit complement
    # by adding 2^hi - 2^lo to the exponent difference.
    j = 0
    while j < m:
        if positive & (1 << j):
            j += 1
            continue
        lo = j
        while j < m and not positive & (1 << j):
            j += 1
        a += 1 << j
        b += 1 << lo
    assert a-b == order and min(a,b) > 0 and max(a.bit_count(), b.bit_count()) <= t+2
    return a, b


def binary_logs(n):
    size = 1 << n
    for f in range(size+1, 2*size, 2):
        powers = []
        z = 1
        while True:
            powers.append(z)
            z <<= 1
            if z & size:
                z ^= f
            if z == 1:
                break
        if len(powers) == size-1:
            log = [0]*size
            for i,z in enumerate(powers):
                log[z] = i
            return powers, log
    raise ArithmeticError("no binary generator polynomial")


def finite_fields():
    tested = failures = 0
    for n in range(2, 11):
        powers, log = binary_logs(n)
        q, group = 1 << n, len(powers)
        for exponent in range(group):
            index = gcd(exponent, group)
            order = group//index
            bad = [bool(int(z) and log[z] % index)
                   for i in range(order) for z in (1 ^ powers[(i*exponent) % group],)]
            # H is the multiplicative group of a subfield exactly in these cases.
            closed = order & (order+1) == 0
            assert any(bad) == (not closed)
            masks = signed_masks(order)
            terms = sum(1 << a.bit_count() for a in masks)-2
            assert any(bad[1:1+terms//2]) == (not closed)
            assert any(bad[1:isqrt(q)]) == (not closed)
            if any(bad):
                points = [i for i in range(order) if bad[i]]
                gaps = [(v-u) % order for u,v in zip(points,points[1:]+points[:1])]
                assert max(gaps) <= terms and min(points) <= 2**(order.bit_length()//4+2)-1
                failures += 1
            # Exact integer version of the additive Fourier lower bound. The
            # set has zero and L consecutive powers, so its size is L+1.
            if index > 1:
                seen = weighted = 0
                for ell in range(1, order+1):
                    weighted += seen
                    if ell < order:
                        seen += bad[ell]
                    size = ell+1
                    deficit = size*(size-1)*(index-1) - 2*weighted*index
                    assert deficit <= 0 or q*deficit**2 <= (size*(index-1)*(q-size))**2
            tested += 1
    print(f"All {tested} nonzero field elements in binary degrees 2–10 passed; "
          f"{failures} generated subgroups failed additive closure.")


if __name__ == "__main__":
    code_bound()
    for t in range(1, 1 << 14, 2):
        signed_masks(t)
    finite_fields()
