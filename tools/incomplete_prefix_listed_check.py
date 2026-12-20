"""Test frame matching and the union bound for overlapping stopped boxes."""
from itertools import product

count = 0
buckets = list(product(range(4), repeat=3))
boxes = [{b for b in buckets if b[i] < 2} for i in range(3)]
prefix = set.union(*boxes)
for frame, age, offset, key in product(range(4), range(3), range(4), range(3)):
    def site(b, f):
        return (b[key]+age-f) % 4
    for sample in range(4):
        listed = {b for b in buckets if site(b, frame) == offset}
        population = {b for b in prefix if frame == sample and site(b, sample) == offset}
        assert population <= listed
        assert len(population) <= sum(len(box & listed) for box in boxes)
        count += 1
print(count, "frame and cover comparisons checked")
