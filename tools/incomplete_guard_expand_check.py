"""Every admissible short shape has exactly two branches per late contact."""
from itertools import product

roles = [(lag,x,bits) for lag in (0,1) for x in ((1024,1025,1026) if lag else (0,1024,1025))
         for bits in product(range(2),repeat=2-lag)]
tiles = set()
for role in roles:
    lag,x,bits = role
    for j in range(1+lag):
        a = x+2049*j
        v = (a//2,a%2,bits[0]) if lag else (x,*bits)
        assert v not in tiles
        tiles.add(v)
for h in range(5):
    total = sum(2**sum(v[0] for v in row) for row in product(roles,repeat=h))
    assert total == len(tiles)**h
print("five guard assignment counts")
