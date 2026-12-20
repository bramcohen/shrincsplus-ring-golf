"""Group joint observations before summing primary histories."""
from itertools import product

count = 0
for q in range(1, 5):
    tickets = list(product(range(3), repeat=2))
    records = {(x[0], tuple(y[0] for y in ys)) for x in tickets
               for ys in product(tickets, repeat=q) if all(y[0] != x[0] for y in ys)}
    assert len(records) == 3*2**q
    for target, helpers in records:
        assert all(y != target for y in helpers)
        count += 1
print(count, "distinct joint observations checked")
