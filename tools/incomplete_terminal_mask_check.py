"""Four strict comparison bits and six event bids."""
from itertools import product
for bits in product(range(2), repeat=4):
    m = sum(b << i for i,b in enumerate(bits))
    assert all((m >> i) & 1 == b for i,b in enumerate(bits))
for a,b in product(range(9),repeat=2):
    for bid, fails in ((0, True), (b+1, b<a), (a+1, False),
                       (0, True), (a+1, False), (b+1, b<a)):
        assert (a>=bid) == fails
print("16 comparison masks and 486 event bids")
