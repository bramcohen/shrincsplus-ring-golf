"""A fixed later observation has at most one earlier role per prefix."""
from fractions import Fraction

count = 0
for gap in range(19):
    modulus = 2049
    factor = pow(2, gap, modulus)
    back = pow(1025, gap, modulus)
    for end in (0, 1024, 2048):
        for prefix in range(1 << gap):
            earlier = (end - prefix) * back % modulus
            assert (factor * earlier + prefix) % modulus == end
            count += 1
        assert (1 << gap) * Fraction(1, 2**(gap+2)) == Fraction(1, 4)
print(count, "padded observations checked")
