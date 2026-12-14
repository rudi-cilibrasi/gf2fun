"""Small cases for the seven-trace product bound, using integer arithmetic."""
from math import comb, isqrt


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    # d^2 < 72t and s = 3d, with d a power of three.
    for t, s_max in ((49, 81), (343, 243)):
        assert (s_max // 3)**2 < 72*t <= s_max**2
        m = isqrt(t-1)
        products = comb(m+6, 6)
        print(t, "max order", s_max*t, "products", products)
        if products <= s_max*t:
            # Include composite candidates too. Every prime of degree t
            # in the interval must pass both modular tests.
            assert not any(pow(2, t, p) == 1 and pow(2, t//7, p) != 1
                           for p in range(2*t+1, s_max*t+1, 2*t))
    assert 2401**3 > 648 * 720**2


if __name__ == "__main__":
    check()
