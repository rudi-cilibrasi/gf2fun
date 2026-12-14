"""Exact bounds for the two losses in the large prime factor argument."""
from fractions import Fraction as F


def main():
    theta = F(9207, 10000)
    alpha = theta-F(1, 2)
    beta = 1-theta/2
    delta = 1-beta-alpha

    # The logarithm of (theta-alpha)/(theta-beta) equals 2 atanh(x).
    x = (beta-alpha)/(2*theta-alpha-beta)
    if not 0 < x < 1 or not 0 < delta < alpha:
        raise ArithmeticError("logarithm bounds out of range")
    terms = 6
    series = sum(x**(2*j+1)/(2*j+1) for j in range(terms))
    tail = x**(2*terms+1)/((2*terms+1)*(1-x*x))
    available = 1-alpha-4*(series+tail)

    def weight(v):
        return (1-v)/(theta-v)**2

    a, b = weight(alpha), weight(1-beta)
    # Integrate a linear chord times the cubic upper bound on log(1+u).
    loss = 8*delta*sum((-1)**(j+1)*(delta/alpha)**j/j *
                       (a/(j+1)+(b-a)/(j+2)) for j in range(1, 4))
    if available <= F(35945, 10**6) or loss >= F(35808, 10**6):
        raise ArithmeticError("insufficient margin")
    print("available >=", available)
    print("loss <=", loss)
    print("margin > 137/1000000")


if __name__ == "__main__":
    main()
