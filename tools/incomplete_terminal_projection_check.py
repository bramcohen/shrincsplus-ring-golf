"""Weighted witnesses on coarse and fine outcomes, including overlapping witnesses."""
from itertools import product
from fractions import Fraction

fine = list(product(range(2), repeat=3))
for cut in (36, 40):
    project = lambda x: x[0 if cut == 36 else 1:]
    for bits in range(256):
        event = [x for i,x in enumerate(fine) if bits & (1<<i)]
        images = {project(x) for x in event}
        weight = Fraction(len(event),len(fine))
        assert weight <= Fraction(sum(project(x) in images for x in fine), len(fine))
print("512 projected events")
