"""Independently check emitted arcs, including every omitted zero entry."""
from collections import defaultdict
from fractions import Fraction
from random import Random

from incomplete_side_witness import witness


def check(minimum, length, height, cap, price, stop, right, scale):
    w = witness(minimum, length, height, cap, price, stop, right, scale)
    cuts = {(j, x): a for j, x, a in w["cuts"]}
    arcs = {(r, j, x): n for r, j, x, n in w["arcs"]}
    assert len(arcs) == len(w["arcs"]) and len(cuts) == len(w["cuts"])
    gap = length if right else length-1
    rows = defaultdict(list)
    for (r, j, x), n in arcs.items():
        rows[r].append((max(0, (2*x-1)*(2**(10-j))), n))

    def total(r, a):
        if r == stop:
            return scale
        return sum(n for left, n in rows[r] if a <= left)

    assert w["value"] == total(0, 0)
    for j in range(minimum, 11):
        for x in range(2**j+1):
            left = max(0, (2*x-1)*2**(10-j))
            end = min(2048, (2*x+1)*2**(10-j))
            if end > stop:
                continue
            a = cuts.pop((j, x), 0)
            assert 0 <= a <= height
            rates = []
            for i in range(height):
                span = 2**(11+i-j)
                hits = sum((stop*2**i + 1024+z - span*(1024+x)) % 2049 < span
                           for z in range(length*2**i+1))
                rates.extend([2048//min(2048, span)]*hits)
            threshold = 2048//min(2048, 2**(11+a-j)) if a < height else 0
            units = cap*threshold + sum(max(0, v-threshold) for v in rates)
            dist = min(x, 1024-x)
            basic = price
            if j < 10 and x in (0, 2**j):
                basic *= max(1, Fraction(24, 2**(10-j)))
            if j == 10 and dist < 512:
                basic += Fraction(1, max(24, 2**((2*dist+1).bit_length())))
            fee = basic*(1+Fraction(units, 2048)/price)
            for r in range(max(0, left-gap), end):
                cost = arcs.pop((r, j, x), 0)
                exact = fee*total(end, r+gap+1)
                assert cost-1 < exact <= cost
    assert not arcs and not cuts


rng = Random(2754)
for _ in range(50):
    length = rng.randint(1, 8)
    check(rng.randrange(6), length, rng.randint(0, 10-(length-1).bit_length()),
          rng.randrange(29), Fraction(rng.randint(1, 12), 1000), rng.randrange(100),
          bool(rng.randrange(2)), 2**rng.randrange(30, 257))
for side in (True, False):
    for stop in (0, 1024, 2043):
        check(0, 5, 7, 6, Fraction(1, 1000), stop, side, 2**256)
print("56 witnesses passed direct transition checks")
