"""Repeated labels either continue as centers or return in the later class."""
from itertools import product

count = 0
for ordinary, repair, incoming, early, late in product((False, True), repeat=5):
    if (ordinary and repair) or (incoming and not ordinary) or (incoming and late):
        continue
    if early and (ordinary or repair or late):
        continue
    if (ordinary or repair) and (incoming or early or late):
        assert incoming != late
        count += 1
print(count, "repeated label patterns checked")
