"""Check the finite calculations for irreducible five-term Dickson compositions."""
from math import comb


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dickson(n):
    """D_n evaluated as a polynomial mask via doubling and the addition law."""
    if n == 0:
        return 0
    if n == 1:
        return 2
    i = n // 2
    if n % 2:
        return multiply(dickson(i), dickson(i+1)) ^ 2
    h = dickson(i)
    return multiply(h,h)


def multiply(a,b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def remainder(f,g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f


def power(exponent, modulus):
    result, x = 1, 2
    while exponent:
        if exponent & 1:
            result = remainder(multiply(result,x),modulus)
        x = remainder(multiply(x,x),modulus)
        exponent >>= 1
    return result


def check():
    for n in range(1,258,2):
        f = dickson(n)
        direct = sum((comb(n-1-j,j) % 2) << (n-2*j) for j in range((n+1)//2))
        require(f == direct, "Dickson coefficient formula")
        for i in range(n.bit_length()-1):
            block = 1 << i
            c = (n-1) % block
            j = block if (n-1) & block == 0 else block+(block+c)//2
            require(block <= j < 2*block <= n and j & ~(n-1-j) == 0, "dyadic block witness")
    for u in range(2,13):
        d = (1<<u)-1
        require(dickson(d).bit_count() == u, "sharp Mersenne example")
    expected = [(0,1,2,4),(0,1,3,4,5),(0,1,2,5,6),(0,1,3)]
    for r,indices in zip((1,3,5,7),expected,strict=True):
        n = 56+r
        observed = tuple(j for j in range(7) if j & ~(n-1-j) == 0)
        require(observed == indices, "degree-seven residue table")
    require(dickson(5) == 0x2a and dickson(7) == 0xa2, "small Dickson masks")
    for d in (11,13):
        require(remainder(dickson(d)^1, 0b11) == 0, "missing linear factor")
    require(remainder(dickson(15)^1,dickson(3)^1) == 0, "missing cubic factor")
    for n,f,primes in [(3,0xb,[7]),(9,0x2a3,[7,73])]:
        order = (1<<n)-1
        require(f == dickson(n)^1 and power(order,f) == 1, "full power")
        for p in primes:
            require(all(p%i for i in range(2,1+int(p**0.5))) and power(order//p,f) != 1,
                    "prime-index power")
        require(n == 3 and order == 7 or n == 9 and order == 7*73, "order factorization")
        # A binary quotient with a unit of order 2^n-1 has every nonzero residue a unit.
        print(f"Degree {n}, mask {f:#x}, full order {order}.")
    print("Verified the coefficient and residue checks for the Dickson classification.")


if __name__ == "__main__":
    check()
