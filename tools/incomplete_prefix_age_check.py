"""Check the worst point rate for every exposed suffix length."""
from fractions import Fraction as F

count = 0
for bits in range(47):
    ceiling = ((1 << bits)+2048)//2049
    price = F(1, 1 << min(11, bits))
    assert F(ceiling, 1 << bits) <= price
    if bits <= 11:
        assert F(ceiling, 1 << bits) == price
    count += 1
print(count, "exposure lengths checked")
