"""Verify the numerical Fourier cancellation bounds with integers only."""
from math import comb

from check_1229_long_covers import FIELD, GROUP, M, N, require, seven, sumset


def audit(m, thirties, reciprocal):
    """Use four summands of length 26 or 30 and exceptional bias 1/reciprocal."""
    require(FIELD == 2**N and N == 1229 and GROUP == FIELD-1 and m > 2**348,
            "wrong parameters")
    require(sum(comb(N, j) for j in range(61)) < 2**342
            and 2*61*63*12 > N*64, "trace tail too large")

    def pivot(size):
        return size*m*GROUP//(GROUP+(size-1)*(m-1))

    product = pivot(sumset(m, 6))**(4-thirties)*pivot(seven(m))**thirties
    require(0 <= thirties <= 4 and reciprocal > 0, "invalid inputs")
    # Fourier error outside H at most 1/N in units of the basic error.
    require(product*m*m*N*N > 24**2*FIELD**4, "cancellation margin too small")
    require(product*m*m*(N*reciprocal)**2 > FIELD**4*(N+reciprocal)**2,
            "exceptional bias too small")
    length = 4*26 + 4*thirties
    print(f"All targets in at most {length+1} powers and exactly {length+2} powers.")
    print(f"At length {length} fewer than {reciprocal**2} times field size / order missed.")


if __name__ == "__main__":
    audit(M, 2, 15)
