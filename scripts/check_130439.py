"""Verify the degree-130439 pentanomial with integer-packed binary polynomial arithmetic."""

from binascii import hexlify
from hashlib import sha256
from math import isqrt


DEGREE = 130439
TAPS = (16, 88, 408)
GROUP_ORDER = (1 << DEGREE) - 1
SMALL_PRIME = 260879
# Each polynomial nibble becomes a byte with coefficients at even bit positions.
SQUARE_DIGITS = bytes.maketrans(
    b"0123456789abcdef",
    bytes(sum(((v >> i) & 1) << (2*i) for i in range(4)) for v in range(16)),
)


def x_power(exponent):
    value = 1
    for bit in bin(exponent)[2:]:
        digits = hexlify(value.to_bytes((value.bit_length()+7)//8, "big"))
        value = int.from_bytes(digits.translate(SQUARE_DIGITS), "big") << (bit == "1")
        while high := value >> DEGREE:
            value = (value & GROUP_ORDER) ^ high
            for tap in TAPS:
                value ^= high << tap
    return value


def main():
    q, remainder = divmod(GROUP_ORDER, SMALL_PRIME)
    if remainder or any(SMALL_PRIME % i == 0 for i in range(2, isqrt(SMALL_PRIME)+1)):
        raise ValueError("invalid small factor")
    if x_power(GROUP_ORDER) != 1:
        raise ValueError("the full power is not one")
    large_power = x_power(q)
    small_power = x_power(SMALL_PRIME)
    forced = sum(1 << i for i in (1, 33, 177, 817))
    if large_power.bit_count() != 65099 or small_power != forced:
        raise ValueError("a prime-index power disagrees")
    digest = sha256(large_power.to_bytes((DEGREE+7)//8, "little")).hexdigest()
    if digest != "ab39c50c1290c48e486b1d6a64e1d10b2daeda09cf58742bfb789de09bc2bc1e":
        raise ValueError("large-exponent residue digest disagrees")
    print(f"Degree {DEGREE}: full power and both index powers passed; large-exponent residue SHA-256 {digest}.")


if __name__ == "__main__":
    main()
