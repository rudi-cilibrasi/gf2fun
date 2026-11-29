"""Verify sufficient lengths for products in the actual q=256 descent bases."""
from math import factorial


def sufficient(degree, excluded, length, block):
    # Products of block norms are monic of degree at most 1228, so evaluation is injective.
    if block*degree >= 1229 or length < 2*block:
        return False
    group = (1 << 1229)-1
    total = (1 << degree) - excluded
    character_bound = 1228*(1 << (degree//2)) + excluded
    gap = length-2*block
    return group*factorial(block)*degree**block*character_bound**gap < total**(gap+block)


def main():
    for degree, excluded, length in ((24, 0, 366), (24, 4336, 367), (32, 132096, 138)):
        if degree == 24 and excluded and excluded != (1 << 12) + (1 << 8) - (1 << 4):
            raise ArithmeticError("incorrect proper-subfield count")
        if degree == 32 and excluded != (1 << 16) + 32*2080:
            raise ArithmeticError("incorrect exceptional set")
        block = 1228//degree
        if not sufficient(degree, excluded, length, block):
            raise ArithmeticError("insufficient product length")
        if any(sufficient(degree,excluded,length-1,k) for k in range(block+1)):
            raise ArithmeticError("a shorter bound is available from the same estimate")
        print(f"{length} factors suffice with constant degree {degree} and {excluded:,} exclusions.")

    # Each index-p coset contains at most this many degree-32 labels.
    size, error = 1 << 32, 1228*(1 << 16)
    primes = [36871, 46703, 10543179280661916121033,
              9536289355314392579996071515160583098298616686033085857]
    prime_floor = 306572802022126287145
    bounds = [(size + (p-1)*error)//(32*p) for p in primes + [prime_floor]*13]
    labels = (size-(1<<16))//32
    primitive = labels-sum(bounds)
    if primitive != 91455241:
        raise ArithmeticError("unexpected primitive count bound")
    print(f"At least {primitive:,} degree-32 evaluations in the q=256 coordinate are primitive.")
    for n, minimum in ((18458527,116580520049840), (18496062,117274065280130)):
        joint = (n*(n-1)-sum(c*(c-1) for c in bounds))//2
        if joint != minimum or 3*joint <= n*(n-1):
            raise ArithmeticError("incorrect generating-pair lower bound")
        print(f"Among {n:,} actual numerator factors, at least {joint:,} unordered pairs generate the group.")


if __name__ == "__main__":
    main()
