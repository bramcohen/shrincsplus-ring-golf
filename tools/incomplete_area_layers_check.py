"""Check weighted follow multiplicities using one wrapped count per layer."""
from fractions import Fraction
from random import Random


def mass(span, start, width, edge, inside):
    base, tail = divmod(span, 2049)
    a = start % 2049
    hits = max(0, min(width-a, tail)) + max(0, min(width, a+tail-2049))
    ends = 2*base + (-start % 2049 < tail) + ((width-1-start) % 2049 < tail)
    return (width*base + hits)*inside + ends*(edge-inside)


rng = Random(2754)
for _ in range(3000):
    width = rng.randrange(2, 2050)
    span = 1 << rng.randrange(1, 22)
    start = rng.randrange(-10**8, 10**8)
    edge = rng.randrange(10**6)
    inside = rng.randrange(10**6)
    amount = sum((span//2049 + ((x-start) % 2049 < span % 2049))
                 * (edge if x in (0, width-1) else inside) for x in range(width))
    assert amount == mass(span, start, width, edge, inside)
    assert amount == mass(span, width-start-span, width, edge, inside)
print("3000 weighted layer sums and reflections passed")


for _ in range(200):
    width = rng.randrange(2, 101)
    span = 1 << rng.randrange(1, 22)
    start = rng.randrange(-10**8, 10**8)
    base = Fraction(rng.randrange(10, 18), 10)
    mark = Fraction(rng.randrange(1, 12), 5)
    price = Fraction(rng.randrange(10), 100)
    power = 1 << rng.randrange(6)

    def fee(mult):
        d = (base**(power*mult)-1)*mark
        return d/(1+price*d)

    edge, inside = fee(1), fee(2)
    exact = sum(Fraction(span//2049 + ((x-start) % 2049 < span % 2049), span)
                * (edge if x in (0, width-1) else inside) for x in range(width))
    assert exact == mass(span, start, width, edge, inside)/span
print("200 rational layer bonuses passed")

for length in range(1, 4097):
    for i in range(max(0, 10-(length-1).bit_length())):
        assert (length << i)+1 <= 513
print("layer widths through length 4096 passed")
